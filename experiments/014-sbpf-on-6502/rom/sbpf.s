; An interpreter for sBPF v3, the machine code of Solana programs, for a 65C02 with 32 KiB of RAM and 32 KiB of ROM.
;
; $0000-$00FF  working memory; the eleven 64-bit registers are in $80-$FF
; $0100-$01FF  the 6502's own stack
; $0200-$05FF  page table of the program's stack (64 frames of 4 KiB)         one byte for every 256 bytes that the program can see:
; $0600-$06FF  page table of the heap (32 KiB)                                  0 = nothing there yet, all zero   1 = outside
; $0700-$0AFF  page table of the input (at most 256 KiB)                        2 = the input's last page         else the page in RAM
; $0B00-$0BFF  return addresses, the clock, what the loader says
; $0C00-$15FF  SHA-256, numbers of 32 bytes, squares for the multiplications
; $1600-$1DFF  registers of the callers, for 64 calls
; $1E00-$7EFF  97 pages, given out when they are needed
; $7F00-$7FFF  left free for the board's ports
; $8000-$D7FF  the sBPF program, as it is in the .so file
; $D800-$FFFF  this code
        .setcpu "65C02"

pc      = $00           ; the sBPF instruction
meter   = $02           ; 3 bytes, counts up; 0 means the budget is gone
ea      = $05           ; where the bytes are in RAM
tp      = $07           ; into a page table
ea1     = $09           ; second byte of the sBPF address
t0      = $0A
size    = $0B
i       = $0C
depth   = $0D
zp      = $0E           ; a page to fill with zeros
nextpg  = $10           ; next free page
inlim   = $11           ; used bytes of the input's last page
lastpg  = $12           ; and where that page is
ready   = $13           ; the squares are there
sign    = $14
n       = $15
cy      = $16
lo      = $17
p1l     = $18
p1h     = $1A
p2l     = $1C
p2h     = $1E
status  = $20           ; how it ended
used    = $21           ; 3 bytes, compute units
u       = $24           ; 4 bytes
v       = $28           ; 4 bytes
t1      = $2C           ; 4 bytes
round   = $30
seeds   = $31
hlen    = $32
blocks  = $33
nf      = $34
e       = $38           ; 8 bytes, an sBPF address
T       = $40           ; 64 bytes of scratch
R       = $80           ; byte k of register r is at R + 16 k + r

PTSTACK = $0200
PTHEAP  = $0600
PTINPUT = $0700
RETLO   = $0B00
RETHI   = $0B40
CLOCK   = $0B80         ; 40 bytes, from the loader
REGION  = $0BE0         ; 20 bytes: for 64 KiB of sBPF addresses, where their page table is, or 0
BUDGET  = $0BD0         ; 3 bytes, from the loader, like the next ones
INLIM   = $0BD3
LASTPG  = $0BD4
NEXTPG  = $0BD5
DATAPTR = $0BD8         ; 3 bytes: where the instruction data is in the input
W       = $0C00
FA      = $0D00
FB      = $0D20
OUT     = $0D40
HB      = $0D60         ; hash, 32 bytes
YY      = $0D80
FU      = $0DA0
SQ1L    = $0E00
SQ1H    = $1000
SQ2L    = $1200
SQ2H    = $1400
SAVED   = $1600         ; 32 rows of 64 bytes
POOLEND = $7F
TEXT    = $8000
TEXTLEN = $D7FE         ; 2 bytes: the program's length

OK      = 1             ; how it ended: the program returned
VIOLATION = 2
BUDGETGONE = 3
DIVZERO = 4
OVERRUN = 5
UNSUPPORTED = 6
TOODEEP = 7
OUTSIDE = 8
UNALIGNED = 9
POINTER = 10
BADSEEDS = 11
LENGTH  = 12
NOROOM  = 13            ; this board is full; Solana has no such error
CPI     = 14            ; stopped at a call of another program

        .org $D800

; ---------------------------------------------------------------- start
reset:  ldx #$ff
        txs
        sei
        cld
        ldx #$7f
@clear: stz R,x
        dex
        bpl @clear
        stz pc
        stz tp
        stz zp
        stz depth
        stz ready
        ldx #19
@region: lda regions,x
        sta REGION,x
        dex
        bpl @region
        inx
@table: stz PTSTACK,x   ; the tables of the other frames and of the heap are made when somebody asks
        inx
        bne @table
        ldx #2
@meter: lda BUDGET,x    ; the counter starts at -budget - 1
        eor #$ff
        sta meter,x
        dex
        bpl @meter
        lda INLIM
        sta inlim
        lda LASTPG
        sta lastpg
        lda NEXTPG
        sta nextpg
        lda #4          ; r1 = 4 << 32, the input
        sta R+64+1
        sta R+64+2      ; r2 = the instruction data in it
        lda DATAPTR
        sta R+2
        lda DATAPTR+1
        sta R+16+2
        lda DATAPTR+2
        sta R+32+2
        lda #2          ; r10 = 2 << 32 + 4096, the end of the first frame
        sta R+64+10
        lda #$10
        sta R+16+10
        lda #>TEXT
        sta pc+1
        bra loop

; ---------------------------------------------------------------- one instruction after the other
next:   clc
        lda pc
        adc #8
        sta pc
        bcc loop
        inc pc+1
loop:   inc meter
        beq more
go:     lda (pc)
        asl a
        tax
        bcs high
        jmp (low,x)
high:   jmp (upper,x)
more:   inc meter+1
        bne go
        inc meter+2
        bne go
        lda #BUDGETGONE
        .byte $2c       ; skips the next two bytes
outside: lda #OUTSIDE
        .byte $2c
violation: lda #VIOLATION
        .byte $2c
divzero: lda #DIVZERO
        .byte $2c
toodeep: lda #TOODEEP
        .byte $2c
unaligned: lda #UNALIGNED
        .byte $2c
pointer: lda #POINTER
        .byte $2c
badseeds: lda #BADSEEDS
        .byte $2c
badlength: lda #LENGTH
        .byte $2c
noroom: lda #NOROOM
        .byte $2c
cpi:    lda #CPI
        .byte $2c
finish: lda #OK
halt:   sta status
        cmp #BUDGETGONE ; then every unit is used
        bne @sub
        lda #$ff
        sta meter
        sta meter+1
        sta meter+2
@sub:   ldx #0          ; used = counter + budget + 1
        sec
@add:   lda meter,x
        adc BUDGET,x
        sta used,x
        inx
        txa
        eor #3
        bne @add
        stp

nothing: lda pc+1       ; the zeros behind the program, or an instruction that does not exist
        sec
        lda pc
        sbc TEXTLEN
        lda pc+1
        sbc TEXTLEN+1
        cmp #>TEXT
        lda #UNSUPPORTED
        bcc halt
        lda #OVERRUN
        bra halt

; ---------------------------------------------------------------- operands
.macro DS               ; X = destination, Y = source
        ldy #1
        lda (pc),y
        tay
        and #15
        tax
        tya
        lsr a
        lsr a
        lsr a
        lsr a
        tay
.endmacro
.macro DST              ; X = destination
        ldy #1
        lda (pc),y
        and #15
        tax
.endmacro
.macro SEXT             ; A = 255 if A is negative, else 0
        asl a
        lda #0
        adc #$ff
        eor #$ff
.endmacro

ds:     DS              ; the same as a subroutine, for what is rare: it costs 12 cycles and saves 20 bytes
        rts
immx:   ldy #4          ; register 11 = the immediate value, 64 bits with sign; X = destination, Y = 11
        lda (pc),y
        sta R+11
        iny
        lda (pc),y
        sta R+16+11
        iny
        lda (pc),y
        sta R+32+11
        iny
        lda (pc),y
        sta R+48+11
        SEXT
        sta R+64+11
        sta R+80+11
        sta R+96+11
        sta R+112+11
        DST
        ldy #11
        rts

zero4:  stz R+64,x      ; the upper half becomes 0
        stz R+80,x
        stz R+96,x
        stz R+112,x
        jmp next
sign4:  lda R+48,x      ; the upper half becomes the sign
        SEXT
up4:    sta R+64,x
        sta R+80,x
        sta R+96,x
        sta R+112,x
        jmp next

; ---------------------------------------------------------------- arithmetic
.macro BIN o, c         ; c bytes of destination o source
        .repeat c, k
        lda R+16*k,x
        o R+16*k,y
        sta R+16*k,x
        .endrepeat
.endmacro

add64i: DST
        ldy #4
        clc
        lda R,x
        adc (pc),y
        sta R,x
        iny
        lda R+16,x
        adc (pc),y
        sta R+16,x
        iny
        lda R+32,x
        adc (pc),y
        sta R+32,x
        iny
        lda R+48,x
        adc (pc),y
        sta R+48,x
        lda (pc),y
        bmi @neg
        bcc @done
        inc R+64,x
        bne @done
        inc R+80,x
        bne @done
        inc R+96,x
        bne @done
        inc R+112,x
@done:  jmp next
@neg:   bcs @done
        lda R+64,x
        sbc #0
        sta R+64,x
        lda R+80,x
        sbc #0
        sta R+80,x
        lda R+96,x
        sbc #0
        sta R+96,x
        lda R+112,x
        sbc #0
        sta R+112,x
        jmp next
add64r: DS
        clc
        BIN adc, 8
        jmp next
sub64i: jsr immx
        bra sub64
sub64r: DS
sub64:  sec
        BIN sbc, 8
        jmp next
or64i:  jsr immx
        bra or64
or64r:  DS
or64:   BIN ora, 8
        jmp next
and64i: jsr immx
        bra and64
and64r: DS
and64:  BIN and, 8
        jmp next
xor64i: jsr immx
        bra xor64
xor64r: jsr ds
xor64:  BIN eor, 8
        jmp next
mov64r: DS
        .repeat 8, k
        lda R+16*k,y
        sta R+16*k,x
        .endrepeat
        jmp next
mov64i: DST
        ldy #4
        lda (pc),y
        sta R,x
        iny
        lda (pc),y
        sta R+16,x
        iny
        lda (pc),y
        sta R+32,x
        iny
        lda (pc),y
        sta R+48,x
        bpl @zero
        lda #$ff
        jmp up4
@zero:  jmp zero4
mov32i: jsr immx
        bra mov32
mov32r: jsr ds
mov32:  .repeat 4, k
        lda R+16*k,y
        sta R+16*k,x
        .endrepeat
        jmp zero4
add32i: jsr immx
        bra add32
add32r: jsr ds
add32:  clc
        BIN adc, 4
        jmp sign4
sub32i: jsr immx
        bra sub32
sub32r: jsr ds
sub32:  sec
        BIN sbc, 4
        jmp sign4
or32i:  jsr immx
        bra or32
or32r:  jsr ds
or32:   BIN ora, 4
        jmp zero4
and32i: jsr immx
        bra and32
and32r: jsr ds
and32:  BIN and, 4
        jmp zero4
xor32i: jsr immx
        bra xor32
xor32r: jsr ds
xor32:  BIN eor, 4
        jmp zero4
neg64:  DST
        sec
        .repeat 8, k
        lda #0
        sbc R+16*k,x
        sta R+16*k,x
        .endrepeat
        jmp next
neg32:  DST
        sec
        .repeat 4, k
        lda #0
        sbc R+16*k,x
        sta R+16*k,x
        .endrepeat
        jmp zero4
lddw:   DST
        ldy #4
        .repeat 4, k
        lda (pc),y
        sta R+16*k,x
        iny
        .endrepeat
        ldy #12
        .repeat 4, k
        lda (pc),y
        sta R+16*k+64,x
        iny
        .endrepeat
        lda #8
        clc
        adc pc
        sta pc
        bcc @same
        inc pc+1
@same:  jmp next
le:     DST             ; only cuts off what is above
        ldy #4
        lda (pc),y
        cmp #32
        beq @four
        bcs @all
        stz R+32,x
        stz R+48,x
@four:  jmp zero4
@all:   jmp next
be:     DST
        ldy #4
        lda (pc),y
        cmp #32
        beq @four
        bcs @eight
        lda R,x
        ldy R+16,x
        sta R+16,x
        sty R,x
        stz R+32,x
        stz R+48,x
        jmp zero4
@four:  .repeat 2, k
        lda R+16*k,x
        ldy R+48-16*k,x
        sta R+48-16*k,x
        sty R+16*k,x
        .endrepeat
        jmp zero4
@eight: .repeat 4, k
        lda R+16*k,x
        ldy R+112-16*k,x
        sta R+112-16*k,x
        sty R+16*k,x
        .endrepeat
        jmp next

; ---------------------------------------------------------------- shifts: first the bits in T, then the bytes on the way back
lsh64i: jsr immx
        bra lsh64
lsh64r: jsr ds
lsh64:  lda R,y
        sta t0
        .repeat 8, k
        stz T+k
        lda R+16*k,x
        sta T+8+k
        .endrepeat
        lda t0
        and #7
        beq @bytes
        tay
@bit:   asl T+8
        .repeat 7, k
        rol T+9+k
        .endrepeat
        dey
        bne @bit
@bytes: lda t0
        lsr a
        lsr a
        lsr a
        and #7
        eor #7          ; 8 - bytes
        inc a
        tay
back8:  .repeat 8, k
        lda a:T+k,y
        sta R+16*k,x
        .endrepeat
        jmp next
rsh64i: jsr immx
        bra rsh64
rsh64r: jsr ds
rsh64:  lda #0
        bra right64
ars64i: jsr immx
        bra ars64
ars64r: jsr ds
ars64:  lda R+112,x
        SEXT
right64: sta T+8
        sta T+9
        sta T+10
        sta T+11
        sta T+12
        sta T+13
        sta T+14
        lda R,y
        sta t0
        .repeat 8, k
        lda R+16*k,x
        sta T+k
        .endrepeat
        lda t0
        and #7
        beq @bytes
        tay
@bit:   lda T+8
        lsr a
        .repeat 8, k
        ror T+7-k
        .endrepeat
        dey
        bne @bit
@bytes: lda t0
        lsr a
        lsr a
        lsr a
        and #7
        tay
        jmp back8
lsh32i: jsr immx
        bra lsh32
lsh32r: jsr ds
lsh32:  lda R,y
        sta t0
        .repeat 4, k
        stz T+k
        lda R+16*k,x
        sta T+4+k
        .endrepeat
        lda t0
        and #7
        beq @bytes
        tay
@bit:   asl T+4
        rol T+5
        rol T+6
        rol T+7
        dey
        bne @bit
@bytes: lda t0
        lsr a
        lsr a
        lsr a
        and #3
        eor #3
        inc a
        tay
back4:  .repeat 4, k
        lda a:T+k,y
        sta R+16*k,x
        .endrepeat
        jmp zero4
rsh32i: jsr immx
        bra rsh32
rsh32r: jsr ds
rsh32:  lda #0
        bra right32
ars32i: jsr immx
        bra ars32
ars32r: jsr ds
ars32:  lda R+48,x
        SEXT
right32: sta T+4
        sta T+5
        sta T+6
        lda R,y
        sta t0
        .repeat 4, k
        lda R+16*k,x
        sta T+k
        .endrepeat
        lda t0
        and #7
        beq @bytes
        tay
@bit:   lda T+4
        lsr a
        ror T+3
        ror T+2
        ror T+1
        ror T
        dey
        bne @bit
@bytes: lda t0
        lsr a
        lsr a
        lsr a
        and #3
        tay
        jmp back4

; ---------------------------------------------------------------- multiplication
; a b = q(a + b) - q(a - b) with q(x) = x x / 4, from four tables of 512 bytes that are made once. SQ1 is one too large, because the carry is
; clear where it is used.
squares: lda ready
        bne @rts
        phx
        phy
        inc ready
        lda #>SQ1L
        sta p1l+1
        lda #>SQ1H
        sta p1h+1
        lda #>SQ2L
        sta p2l+1
        lda #>SQ2H
        sta p2h+1
        stz u           ; u = q(x), v = half of x + 1
        stz u+1
        stz v
        ldx #0
        ldy #255
        clc
@low:   lda u+1         ; x = 0, 2, .. 254, and x + 1 at the same time
        sta SQ2H,y
        sta SQ2H+255,x
        sta SQ1H,x
        lda u
        sta SQ2L,y
        sta SQ2L+255,x
        inc a
        sta SQ1L,x
        bne @nc
        inc SQ1H,x
@nc:    lda u           ; q(x + 1) = q(x) + x / 2
        adc v
        sta u
        bcc @same
        inc u+1
        clc
@same:  inx
        txa             ; every second time v grows
        lsr a
        bcc @even
        inc v
@even:  clc
        dey
        txa
        bne @low
@high:  lda u           ; x = 256 .. 511
        adc #1
        sta SQ1L+256,x
        lda u+1
        adc #0
        sta SQ1H+256,x
        lda u
        adc v
        sta u
        bcc @same2
        inc u+1
@same2: inx
        txa
        lsr a
        bcc @even2
        inc v
@even2: clc
        txa
        bne @high
        ply
        plx
@rts:   rts

; T[x-1] = T[x] + A * FB[x] with its carries, for x below n
row:    sta p1l
        sta p1h
        eor #$ff
        sta p2l
        sta p2h
        stz cy
        ldx #0
        clc
@col:   ldy FB,x
        lda (p1l),y
        sbc (p2l),y
        sta lo
        lda (p1h),y
        sbc (p2h),y
        tay
        clc
        lda lo
        adc cy
        bcc @small
        iny
        clc
@small: adc T,x
        sta T-1,x
        tya
        adc #0
        sta cy
        inx
        cpx n
        bcc @col
        lda cy
        sta T-1,x
        rts

mul64i: jsr immx
        bra mul64
mul64r: jsr ds
mul64:  jsr mul
        ldx t0
        .repeat 8, k
        lda OUT+k
        sta R+16*k,x
        .endrepeat
        jmp next
mul32i: jsr immx
        bra mul32
mul32r: jsr ds
mul32:  jsr mul
        ldx t0
        .repeat 4, k
        lda OUT+k
        sta R+16*k,x
        .endrepeat
        jmp sign4
mul:    stx t0          ; OUT = register x times register y, the lower 64 bits
        .repeat 8, k
        lda R+16*k,x
        sta FB+k
        stz T+k
        lda R+16*k,y
        sta FA+k
        .endrepeat
        ldx #8          ; only the bytes of both that are not 0
@other: dex
        bmi @zero
        lda FB,x
        beq @other
        inx
        cpx #8
        bcs @eight
        inx             ; one more, for the carry
@eight: stx n
        ldx #8
@top:   dex
        bmi @zero
        lda FA,x
        beq @top
        stx size
        stz i
        lda ready       ; the squares are only worth their 30,000 cycles when somebody has made them already
        beq bitwise
@rows:  ldx i
        lda FA,x
        jsr row
        ldx i
        lda T-1
        sta OUT,x
        txa             ; nothing above 64 bits
        clc
        adc n
        cmp #8
        bcc @fits
        dec n
@fits:  cpx size
        inx
        stx i
        bcc @rows
        ldy #0          ; the rest is still in T
@rest:  cpx #8
        bcs @rts
        lda a:T,y
        sta OUT,x
        iny
        inx
        bra @rest
@zero:  ldx #7
@z:     stz OUT,x
        dex
        bpl @z
@rts:   rts

bitwise: ldy size       ; the shorter one is the factor
        cpy n
        bcc @byte
        ldx #7
@swap:  lda FA,x
        ldy FB,x
        sta FB,x
        tya
        sta FA,x
        dex
        bpl @swap
        ldy n
        dey
        dey
@byte:  lda FA,y        ; T = T * 2, and + FB where the factor has a bit
        sta lo
        ldx #8
@bit:   asl T
        .repeat 7, k
        rol T+1+k
        .endrepeat
        asl lo
        bcc @no
        clc
        .repeat 8, k
        lda T+k
        adc FB+k
        sta T+k
        .endrepeat
@no:    dex
        bne @bit
        dey
        bpl @byte
        ldx #7
@copy:  lda T,x
        sta OUT,x
        dex
        bpl @copy
        rts

; ---------------------------------------------------------------- division: T = dividend and quotient, T+8 = remainder, T+16 = divisor
.macro DIVIDE c
        .local some
        lda R,y
        .repeat c-1, k
        ora R+16*k+16,y
        .endrepeat
        bne some
        jmp divzero
some:   .repeat c, k
        lda R+16*k,x
        sta T+k
        lda R+16*k,y
        sta T+16+k
        .endrepeat
.endmacro
.macro BACK8 from
        ldx t0
        .repeat 8, k
        lda from+k
        sta R+16*k,x
        .endrepeat
        jmp next
.endmacro
.macro BACK4 from
        ldx t0
        .repeat 4, k
        lda from+k
        sta R+16*k,x
        .endrepeat
        jmp zero4
.endmacro
div64i: jsr immx
        bra div64
div64r: jsr ds
div64:  DIVIDE 8
        jsr divide
        BACK8 T
mod64i: jsr immx
        bra mod64
mod64r: jsr ds
mod64:  DIVIDE 8
        jsr divide
        BACK8 T+8
div32i: jsr immx
        bra div32
div32r: jsr ds
div32:  DIVIDE 4
        jsr div4
        BACK4 T
mod32i: jsr immx
        bra mod32
mod32r: jsr ds
mod32:  DIVIDE 4
        jsr div4
        BACK4 T+8
div4:   stz T+4
        stz T+5
        stz T+6
        stz T+7
        stz T+20
        stz T+21
        stz T+22
        stz T+23
divide: stx t0
        .repeat 8, k
        stz T+8+k
        .endrepeat
        ldy #64
@skip:  lda T+7         ; bytes of zero in front of the dividend cost little
        bne @first
        jsr @byte
        bne @skip
@rts:   rts
@byte:  .repeat 15, k
        lda T+14-k
        sta T+15-k
        .endrepeat
        stz T
        tya
        sec
        sbc #8
        tay
        rts
@first: ldx #7          ; and as many bytes as the divisor has, less one, are still smaller than it
@len:   lda T+16,x
        bne @move
        dex
        bra @len
@more:  jsr @byte
        beq @rts
        dex
@move:  txa
        bne @more
@bits:  lda T+20
        ora T+21
        ora T+22
        ora T+23
        bne @bit
        jmp @short
@bit:   asl T
        .repeat 15, k
        rol T+1+k
        .endrepeat
        stz lo          ; the 65th bit
        rol lo
        sec
        .repeat 8, k
        lda T+8+k
        sbc T+16+k
        sta T+24+k
        .endrepeat
        lda lo
        sbc #0
        bcc @no
        .repeat 8, k
        lda T+24+k
        sta T+8+k
        .endrepeat
        inc T
@no:    dey
        bne @bit
        rts
@short: asl T           ; the divisor has at most 32 bits
        .repeat 12, k
        rol T+1+k
        .endrepeat
        sec
        .repeat 4, k
        lda T+8+k
        sbc T+16+k
        sta T+24+k
        .endrepeat
        lda T+12
        sbc #0
        bcc @no2
        sta T+12
        .repeat 4, k
        lda T+24+k
        sta T+8+k
        .endrepeat
        inc T
@no2:   dey
        bne @short
        rts

; ---------------------------------------------------------------- jumps
ja:
take:   ldy #2
        lda (pc),y
        sta t0
        iny
        lda (pc),y
jump8:  asl t0
        rol a
        asl t0
        rol a
        asl t0
        rol a
        tay
        clc
        lda t0
        adc pc
        sta pc
        tya
        adc pc+1
        sta pc+1
        jmp next
stay:   jmp next

jeq64i: DST
        ldy #4
        lda (pc),y
        cmp R,x
        bne stay
        iny
        lda (pc),y
        cmp R+16,x
        bne stay
        iny
        lda (pc),y
        cmp R+32,x
        bne stay
        iny
        lda (pc),y
        cmp R+48,x
        bne stay
        SEXT
        cmp R+64,x
        bne stay
        cmp R+80,x
        bne stay
        cmp R+96,x
        bne stay
        cmp R+112,x
        beq take
        bra stay
jne64i: DST
        ldy #4
        lda (pc),y
        cmp R,x
        bne takea
        iny
        lda (pc),y
        cmp R+16,x
        bne takea
        iny
        lda (pc),y
        cmp R+32,x
        bne takea
        iny
        lda (pc),y
        cmp R+48,x
        bne takea
        SEXT
        cmp R+64,x
        bne takea
        cmp R+80,x
        bne takea
        cmp R+96,x
        bne takea
        cmp R+112,x
        bne takea
        jmp next
takea:  jmp take
.macro EQ c, no         ; to `no` unless the first c bytes are the same
        .repeat c, k
        lda R+16*k,x
        cmp R+16*k,y
        bne no
        .endrepeat
.endmacro
.macro TEST c           ; A is not 0 if the two have a bit in common
        .local yes
        .repeat c, k
        lda R+16*k,x
        and R+16*k,y
        bne yes
        .endrepeat
        jmp next
yes:    jmp take
.endmacro
.macro GE c, p, q       ; carry set if p >= q, N xor V if p < q with signs
        lda R,p
        cmp R,q
        .repeat c-1, k
        lda R+16*k+16,p
        sbc R+16*k+16,q
        .endrepeat
.endmacro
.macro UNSIGNED c, p, q, br
        .local yes
        GE c, p, q
        br yes
        jmp next
yes:    jmp take
.endmacro
.macro SIGNED c, p, q, br
        .local yes, same
        GE c, p, q
        bvc same
        eor #$80
same:   asl a           ; carry set if p < q
        br yes
        jmp next
yes:    jmp take
.endmacro
jeq64r: DS
        EQ 8, stay2
        jmp take
jne64r: DS
        EQ 8, take2
stay2:  jmp next
take2:  jmp take
jset64i: jsr immx
        bra jset64
jset64r: jsr ds
jset64: TEST 8
jgt64i: jsr immx
        bra jgt64
jgt64r: DS
jgt64:  UNSIGNED 8, y, x, bcc
jge64i: jsr immx
        bra jge64
jge64r: DS
jge64:  UNSIGNED 8, x, y, bcs
jlt64i: jsr immx
        bra jlt64
jlt64r: DS
jlt64:  UNSIGNED 8, x, y, bcc
jle64i: jsr immx
        bra jle64
jle64r: DS
jle64:  UNSIGNED 8, y, x, bcs
jsgt64i: jsr immx
        bra jsgt64
jsgt64r: jsr ds
jsgt64: SIGNED 8, y, x, bcs
jsge64i: jsr immx
        bra jsge64
jsge64r: jsr ds
jsge64: SIGNED 8, x, y, bcc
jslt64i: jsr immx
        bra jslt64
jslt64r: jsr ds
jslt64: SIGNED 8, x, y, bcs
jsle64i: jsr immx
        bra jsle64
jsle64r: jsr ds
jsle64: SIGNED 8, y, x, bcc

jeq32i: jsr immx
        bra jeq32
jeq32r: jsr ds
jeq32:  EQ 4, stay3
take3:  jmp take
jne32i: jsr immx
        bra jne32
jne32r: jsr ds
jne32:  EQ 4, take3
stay3:  jmp next
jset32i: jsr immx
        bra jset32
jset32r: jsr ds
jset32: TEST 4
jgt32i: jsr immx
        bra jgt32
jgt32r: jsr ds
jgt32:  UNSIGNED 4, y, x, bcc
jge32i: jsr immx
        bra jge32
jge32r: jsr ds
jge32:  UNSIGNED 4, x, y, bcs
jlt32i: jsr immx
        bra jlt32
jlt32r: jsr ds
jlt32:  UNSIGNED 4, x, y, bcc
jle32i: jsr immx
        bra jle32
jle32r: jsr ds
jle32:  UNSIGNED 4, y, x, bcs
jsgt32i: jsr immx
        bra jsgt32
jsgt32r: jsr ds
jsgt32: SIGNED 4, y, x, bcs
jsge32i: jsr immx
        bra jsge32
jsge32r: jsr ds
jsge32: SIGNED 4, x, y, bcc
jslt32i: jsr immx
        bra jslt32
jslt32r: jsr ds
jslt32: SIGNED 4, x, y, bcs
jsle32i: jsr immx
        bra jsle32
jsle32r: jsr ds
jsle32: SIGNED 4, y, x, bcc

; ---------------------------------------------------------------- memory
; The fast way: X = the register with the address. Everything unusual goes to `slow`, which starts again and is right in every case.
.macro ADDRESS c
        .local away, carry, fine, there
        ldy #2
        clc
        lda (pc),y
        adc R,x
        sta ea
        iny
        lda (pc),y
        adc R+16,x
        sta ea1
        lda (pc),y
        bcs carry
        bpl fine
away:   jmp slow
carry:  bpl away        ; the upper bytes stay as they are, or `slow` looks at them
fine:   lda R+48,x
        ora R+80,x
        ora R+96,x
        ora R+112,x
        bne away
        lda R+32,x
        cmp #4
        bcs away
        lda R+64,x
        cmp #5
        bcs away
        asl a
        asl a
        ora R+32,x
        tay
        lda REGION,y
        beq away
        sta tp+1
        .if c > 1
        lda ea
        cmp #257-c
        bcs away
        .endif
        ldy ea1
        lda (tp),y
        cmp #3
        bcs there
        jsr special
there:  sta ea+1
.endmacro
.macro BASESRC          ; X = source
        ldy #1
        lda (pc),y
        lsr a
        lsr a
        lsr a
        lsr a
        tax
.endmacro
.macro FETCH c          ; c bytes from RAM into register x
        lda (ea)
        sta R,x
        .repeat c-1, k
        ldy #k+1
        lda (ea),y
        sta R+16*k+16,x
        .endrepeat
.endmacro
.macro KEEP c           ; c bytes of register x into RAM
        lda R,x
        sta (ea)
        .repeat c-1, k
        ldy #k+1
        lda R+16*k+16,x
        sta (ea),y
        .endrepeat
.endmacro
where:  ADDRESS 8       ; the same as a subroutine
        rts
special: cmp #1         ; A = what the page table says: 0, 1 or 2
        bcc @new
        beq slow
        lda ea
        clc
        adc #7
        bcs slow
        cmp inlim
        bcs slow
        lda lastpg
        rts
@new:   jsr newpage
        sta (tp),y
        rts
slow:   ldx #$ff
        txs
        lda (pc)
        and #3
        dec a
        beq slowly
        DST
        jmp slowstore
slowly: BASESRC
        jmp slowload
ldx8:   BASESRC
        ADDRESS 8
        DST
        FETCH 8
        jmp next
ldx4:   BASESRC
        jsr where
        DST
        FETCH 4
        jmp zero4
ldx2:   BASESRC
        jsr where
        DST
        FETCH 2
zero6:  stz R+32,x
        stz R+48,x
        jmp zero4
ldx1:   BASESRC
        ADDRESS 1
        DST
        lda (ea)
        sta R,x
        stz R+16,x
        bra zero6
stx8:   DST
        ADDRESS 8
        BASESRC
        KEEP 8
        jmp next
stx4:   DST
        jsr where
        BASESRC
        KEEP 4
        jmp next
stx2:   DST
        jsr where
        BASESRC
        KEEP 2
        jmp next
stx1:   DST
        jsr where
        BASESRC
        lda R,x
        sta (ea)
        jmp next
st8:    DST
        jsr where
        jsr four
        SEXT
        ldy #4
@sign:  sta (ea),y
        iny
        cpy #8
        bcc @sign
        jmp next
st4:    DST
        jsr where
        jsr four
        jmp next
st2:    DST
        jsr where
        jsr two
        jmp next
st1:    DST
        jsr where
        ldy #4
        lda (pc),y
        sta (ea)
        jmp next
four:   ldy #6
        lda (pc),y
        ldy #2
        sta (ea),y
        ldy #7
        lda (pc),y
        ldy #3
        sta (ea),y
        pha
        jsr two
        pla
        rts
two:    ldy #4
        lda (pc),y
        sta (ea)
        iny
        lda (pc),y
        ldy #1
        sta (ea),y
        rts

; the full 64-bit address of the instruction into e; X = the register with the address
address: ldy #3
        lda (pc),y
        SEXT
        sta sign
        dey
        clc
        lda (pc),y
        adc R,x
        sta e
        iny
        lda (pc),y
        adc R+16,x
        sta e+1
        .repeat 6, k
        lda R+16*k+32,x
        adc sign
        sta e+2+k
        .endrepeat
        lda (pc)        ; the size from the instruction: 61 69 71 79, and the same for the others
        and #$18
        lsr a
        lsr a
        lsr a
        tay
        lda sizes,y
        sta size
        rts
sizes:  .byte 4, 2, 1, 8

; ea = where the byte at e is in RAM; a page that is not there yet is made. X stays.
find:   lda e+3
        ora e+5
        ora e+6
        ora e+7
        bne @bad
        lda e+2
        cmp #4
        bcs @bad
        lda e+4
        cmp #5
        bcs @bad
        asl a
        asl a
        ora e+2
        tay
        lda REGION,y
        beq @table
        sta tp+1
        ldy e+1
        lda (tp),y
        cmp #3
        bcc @special
@found: sta ea+1
        lda e
        sta ea
        rts
@bad:   jmp violation
@special: cmp #1
        beq @bad
        bcs @last
        jsr newpage
        sta (tp),y
        bra @found
@table: cpy #9          ; frames 16 to 63 and the heap get their page tables here
        bcc @bad
        cpy #13
        bcs @bad
        phx
        tya
        tax
        sbc #5          ; 9 to 12 become 3 to 6: the carry is clear
        sta REGION,x
        sta tp+1
        ldy #0
        tya
@clear: sta (tp),y
        iny
        bne @clear
        cpx #12
        bne @done
        inc a
        ldy #128
@half:  sta (tp),y
        iny
        bne @half
@done:  plx
        bra find
@last:  lda e
        cmp inlim
        bcs @bad
        lda lastpg
        bra @found
regions: .byte 0, 0, 0, 0, 0, 0, 0, 0, >PTSTACK, 0, 0, 0, 0, 0, 0, 0, >PTINPUT, >PTINPUT+1, >PTINPUT+2, >PTINPUT+3

newpage: lda nextpg     ; A = a page of zeros; X and Y stay
        cmp #POOLEND
        bcs @full
        inc nextpg
        phy
        sta zp+1
        pha
        lda #0
        ldy #0
@clear: .repeat 8, k
        sta (zp),y
        iny
        .endrepeat
        bne @clear
        pla
        ply
        rts
@full:  jmp noroom

forward: inc e          ; the next address
        bne @rts
        inc e+1
        bne @rts
        inc e+2
        bne @rts
        inc e+3
        bne @rts
        inc e+4
@rts:   rts

slowload: jsr address
        ldx #0
@byte:  jsr find
        lda (ea)
        sta T,x
        jsr forward
        inx
        cpx size
        bcc @byte
@fill:  cpx #8
        bcs @full
        stz T,x
        inx
        bra @fill
@full:  DST
        .repeat 8, k
        lda T+k
        sta R+16*k,x
        .endrepeat
        jmp next
slowstore: jsr address
        lda (pc)        ; class 2 stores the immediate value, class 3 a register
        lsr a
        bcs @reg
        jsr immx
        bra @value
@reg:   BASESRC
        txa
        tay
@value: .repeat 8, k
        lda R+16*k,y
        sta T+k
        .endrepeat
        ldx #0
@byte:  jsr find
        lda T,x
        sta (ea)
        jsr forward
        inx
        cpx size
        bcc @byte
        jmp next

; ---------------------------------------------------------------- calls
call:   ldy #1
        lda (pc),y
        and #$f0
        bne @inner
        jmp syscall
@inner: cmp #$10
        bne unknown
        jsr push
        ldy #4
        lda (pc),y
        sta t0
        iny
        lda (pc),y
        jmp jump8
unknown: lda #UNSUPPORTED
        jmp halt
callx:  DST
        phx
        jsr push
        plx
        lda R+80,x      ; the program is at 1 << 32
        ora R+96,x
        ora R+112,x
        ora R+48,x
        ora R+32,x
        bne @out
        lda R+64,x
        dec a
        bne @out
        lda R,x
        cmp TEXTLEN
        lda R+16,x
        sbc TEXTLEN+1
        bcs @out
        lda R,x
        and #$f8
        sta pc
        lda R+16,x
        adc #>TEXT
        sta pc+1
        jmp loop
@out:   jmp outside
exit:   lda depth
        bne @back
        jmp finish
@back:  dec depth
        ldx depth
        .repeat 4, j
        .repeat 8, k
        lda SAVED+64*(8*j+k),x
        sta R+6+j+16*k
        .endrepeat
        .endrepeat
        lda R+16+10
        sec
        sbc #$10
        sta R+16+10
        bcs @same
        dec R+32+10
@same:  lda RETLO,x
        sta pc
        lda RETHI,x
        sta pc+1
        jmp next
push:   ldx depth
        lda pc
        sta RETLO,x
        lda pc+1
        sta RETHI,x
        .repeat 4, j
        .repeat 8, k
        lda R+6+j+16*k
        sta SAVED+64*(8*j+k),x
        .endrepeat
        .endrepeat
        inc depth
        lda depth
        cmp #64
        bcs @deep
        lda R+16+10
        adc #$10
        sta R+16+10
        bcc @rts
        inc R+32+10
@rts:   rts
@deep:  jmp toodeep

; ---------------------------------------------------------------- calls of the runtime
syscall: ldx #0         ; which one: the instruction carries a hash of the name
@try:   ldy #4
@same:  lda (pc),y
        cmp names,x
        bne @other
        inx
        iny
        cpy #8
        bcc @same
        txa
        lsr a
        tax
        jmp (sysgo-2,x)
@other: txa
        ora #3
        inc a
        tax
        cpx #sysgo-names
        bcc @try
        jmp unknown
names:  .byte $e9, $5f, $6b, $d5        ; sol_get_clock_sysvar
        .byte $3c, $32, $77, $93        ; sol_create_program_address
        .byte $85, $9c, $2b, $a2        ; sol_invoke_signed_c
sysgo:  .word getclock, makeaddress, invoke

charge: clc             ; A and Y = units, low and high
        adc meter
        sta meter
        tya
        adc meter+1
        sta meter+1
        bcc @rts
        inc meter+2
        bne @rts
        lda #BUDGETGONE
        jmp halt
@rts:   rts

ret0:   ldx #0
        bra ret
ret1:   ldx #1
ret:    stx R
        ldx #0
        stz R+16,x
        stz R+32,x
        stz R+48,x
        jmp zero4

argument: .repeat 8, k  ; e = register x
        lda R+16*k,x
        sta e+k
        .endrepeat
        rts
reach:  pha             ; are the A bytes at e inside one region? e stays
        jsr find
        pla
        dec a
        pha
        clc
        adc e
        sta e
        bcc @same
        inc e+1
        bne @same
        inc e+2
        bne @same
        inc e+3
@same:  jsr find
        pla
        sta t0
        sec
        lda e
        sbc t0
        sta e
        lda e+1
        sbc #0
        sta e+1
        lda e+2
        sbc #0
        sta e+2
        lda e+3
        sbc #0
        sta e+3
        rts

getclock: lda #140
        ldy #0
        jsr charge
        ldx #1
        jsr argument
        lda e+5
        ora e+6
        ora e+7
        bne @wrong
        lda e+4
        cmp #4
        bcs @wrong
        lda #40
        jsr reach
        lda e
        and #7
        bne @odd
        ldx #0
@byte:  jsr find
        lda CLOCK,x
        sta (ea)
        jsr forward
        inx
        cpx #40
        bcc @byte
        jmp ret0
@wrong: jmp pointer
@odd:   jmp unaligned
invoke: jmp cpi

; the address of an account that belongs to a program: SHA-256 of the seeds, the program and a fixed text, which must not be a point of the curve
makeaddress: lda #<1500
        ldy #>1500
        jsr charge
        jsr shastart
        lda R+112+2
        cmp #8
        bcc *+5
        jmp @length
        lda R+32+2
        .repeat 5, k
        ora R+48+16*k+2
        .endrepeat
        beq *+5        ; a megabyte of seeds fits nowhere
        jmp @far
        ldx #1
        jsr argument
        lda R+2
        ora R+16+2
        bne *+5         ; no seeds
        jmp @id
        jsr find
        lda R+2         ; the last byte: e + 16 * count - 1
        sta t0
        lda R+16+2
        ldx #0
        stx t1
        ldx #4
@times: asl t0
        rol a
        rol t1
        dex
        bne @times
        tay
        clc
        lda t0
        adc e
        sta e
        tya
        adc e+1
        sta e+1
        lda t1
        adc e+2
        sta e+2
        bcc @noc
        inc e+3
@noc:   lda e
        bne @dec
        lda e+1
        bne @dec1
        lda e+2
        bne @dec2
        dec e+3
@dec2:  dec e+2
@dec1:  dec e+1
@dec:   dec e
        jsr find
        lda R+1
        and #7
        beq *+5
        jmp @odd
        lda R+16+2
        beq *+5
        jmp @many
        lda R+2
        cmp #17
        bcc *+5
        jmp @many
        sta seeds
        stz i           ; 16 times the number of the seed
@seed:  ldx #1          ; e = the seed's entry: address and length
        jsr argument
        clc
        lda e
        adc i
        sta e
        bcc @noc2
        inc e+1
        bne @noc2
        inc e+2
@noc2:  ldx #0
@entry: jsr find
        lda (ea)
        sta T,x
        jsr forward
        inx
        cpx #16
        bcc @entry
        lda T+9
        .repeat 6, k
        ora T+10+k
        .endrepeat
        bne @many
        lda T+8
        beq @none
        cmp #33
        bcs @many
        ldx #7
@copy:  lda T,x
        sta e,x
        dex
        bpl @copy
        lda T+8
        jsr absorb
@none:  lda i
        clc
        adc #16
        sta i
        dec seeds
        bne @seed
@id:    ldx #3
        jsr argument
        lda #32
        jsr absorb
        ldx #0
@text:  lda marker,x
        phx
        jsr shabyte
        plx
        inx
        cpx #21
        bcc @text
        jsr shaend
        jsr oncurve
        bcs @curve
        ldx #4
        jsr argument
        lda #32
        jsr reach
        ldx #0
@out:   jsr find
        lda HB,x
        sta (ea)
        jsr forward
        inx
        cpx #32
        bcc @out
        jmp ret0
@curve: jmp ret1
@length: jmp badlength
@far:   jmp violation
@odd:   jmp unaligned
@many:  jmp badseeds
marker: .byte $50, $72, $6f, $67, $72, $61, $6d, $44, $65, $72, $69, $76, $65, $64, $41, $64, $64, $72, $65, $73, $73
absorb: pha             ; A bytes at e into the hash
        jsr reach
        pla
        sta size
@byte:  jsr find
        lda (ea)
        jsr shabyte
        jsr forward
        dec size
        bne @byte
        rts

; ---------------------------------------------------------------- SHA-256. Words have their low byte first here; W is the message, 64 words
shastart: ldx #31
@copy:  lda shah,x
        sta HB,x
        dex
        bpl @copy
        stz hlen
        stz blocks
        rts
shabyte: pha
        lda hlen
        eor #3
        tax
        pla
        sta W,x
        inc hlen
        bit hlen
        bvc @rts
        stz hlen
        inc blocks
        jmp compress
@rts:   rts
shaend: lda hlen        ; at most 8191 bytes
        sta lo
        lda blocks
        sta cy
        lda #$80
@pad:   jsr shabyte
        lda hlen
        cmp #56
        beq @len
        lda #0
        bra @pad
@len:   ldx #5
@zero:  phx
        lda #0
        jsr shabyte
        plx
        dex
        bpl @zero
        asl cy          ; the length in bits: blocks * 512 + bytes * 8
        lda lo
        asl a
        asl a
        asl a
        sta lo
        lda #0
        rol a
        ora cy
        jsr shabyte
        lda lo
        jsr shabyte
        ldx #28         ; the result has the high byte first
@turn:  lda HB,x
        ldy HB+3,x
        sta HB+3,x
        tya
        sta HB,x
        lda HB+1,x
        ldy HB+2,x
        sta HB+2,x
        tya
        sta HB+1,x
        dex
        dex
        dex
        dex
        bpl @turn
        rts

.macro ROTR w           ; a word turned right by one bit
        lda w
        lsr a
        ror w+3
        ror w+2
        ror w+1
        ror w
.endmacro
.macro ROTL w
        lda w+3
        asl a
        rol w
        rol w+1
        rol w+2
        rol w+3
.endmacro
.macro MIX from         ; u = (u turned right by one byte) xor the word at from,x
        ldy u
        lda u+1
        eor from,x
        sta u
        lda u+2
        eor from+1,x
        sta u+1
        lda u+3
        eor from+2,x
        sta u+2
        tya
        eor from+3,x
        sta u+3
.endmacro
compress: phx
        phy
        ldy #64
@word:  .repeat 4, k
        lda W-8+k,y     ; the word two back
        sta u+k
        .endrepeat
        ROTR u
        .repeat 4, k
        lda u+((k+2)&3)
        sta v+k
        .endrepeat
        ROTR u
        lda u+1
        eor v
        sta v
        lda u+2
        eor v+1
        sta v+1
        lda u+3
        and #$3f
        eor v+2
        sta v+2
        ROTR u
        clc             ; and the word seven back
        .repeat 4, k
        lda u+((k+2)&3)
        eor v+k
        adc W-28+k,y
        sta t1+k
        .endrepeat
        .repeat 4, k
        lda W-60+k,y    ; the word fifteen back
        sta u+k
        .endrepeat
        ROTR u
        ROTR u
        .repeat 4, k
        lda u+((k+2)&3)
        sta v+k
        .endrepeat
        ROTR u
        lda u
        eor v
        sta v
        lda u+1
        eor v+1
        sta v+1
        lda u+2
        eor v+2
        sta v+2
        lda u+3
        and #$1f
        eor v+3
        sta v+3
        .repeat 4, k
        lda W-60+((k+1)&3),y
        sta u+k
        .endrepeat
        ROTL u
        clc
        .repeat 4, k
        lda u+k
        eor v+k
        adc t1+k
        sta t1+k
        .endrepeat
        clc             ; and the word sixteen back
        .repeat 4, k
        lda t1+k
        adc W-64+k,y
        sta W+k,y
        .endrepeat
        iny
        iny
        iny
        iny
        beq @rounds
        jmp @word
@rounds: ldx #31
@state: lda HB,x
        sta T+32,x
        dex
        bpl @state
        stz round
        ldx #32         ; a b c d e f g h are at T,x; every round moves x down by one word
@round: lda T+18,x      ; u = e turned by 14, then by 11, then by 6
        sta u
        lda T+19,x
        sta u+1
        lda T+16,x
        sta u+2
        lda T+17,x
        sta u+3
        ROTL u
        ROTL u
        .repeat 4, k
        lda u+k
        eor T+16+k,x
        sta u+k
        .endrepeat
        ROTL u
        ROTL u
        ROTL u
        MIX T+16
        ROTL u
        ROTL u
        ldy round
        clc
        .repeat 4, k    ; t1 = h + K + W
        lda T+28+k,x
        adc shak+k,y
        sta t1+k
        .endrepeat
        clc
        .repeat 4, k
        lda t1+k
        adc W+k,y
        sta t1+k
        .endrepeat
        clc
        .repeat 4, k    ; + choose(e, f, g)
        lda T+20+k,x
        eor T+24+k,x
        and T+16+k,x
        eor T+24+k,x
        adc t1+k
        sta t1+k
        .endrepeat
        clc             ; + the turned e
        .repeat 4, k
        lda u+((k+1)&3)
        adc t1+k
        sta t1+k
        .endrepeat
        clc             ; d = d + t1
        .repeat 4, k
        lda T+12+k,x
        adc t1+k
        sta T+12+k,x
        .endrepeat
        .repeat 4, k    ; u = a turned by 9, then by 11, then by 2
        lda T+((k+1)&3),x
        sta u+k
        .endrepeat
        ROTR u
        .repeat 4, k
        lda u+k
        eor T+k,x
        sta u+k
        .endrepeat
        ROTR u
        ROTR u
        ROTR u
        MIX T
        ROTR u
        ROTR u
        clc
        .repeat 4, k    ; t1 = t1 + majority(a, b, c)
        lda T+k,x
        eor T+4+k,x
        sta v
        lda T+4+k,x
        eor T+8+k,x
        and v
        eor T+4+k,x
        adc t1+k
        sta t1+k
        .endrepeat
        clc
        .repeat 4, k    ; the new a
        lda u+k
        adc t1+k
        sta T-4+k,x
        .endrepeat
        dex
        dex
        dex
        dex
        bne @here
        ldx #31
@up:    lda T,x
        sta T+32,x
        dex
        bpl @up
        ldx #32
@here:  lda round
        clc
        adc #4
        sta round
        beq @sum
        jmp @round
@sum:   ldx #0
@words: clc
        .repeat 4, k
        lda HB+k,x
        adc T+32+k,x
        sta HB+k,x
        .endrepeat
        inx
        inx
        inx
        inx
        cpx #32
        bcc @words
        ply
        plx
        rts

; ---------------------------------------------------------------- is HB a point of the curve 25519?
; y is one if (y y - 1) (d y y + 1) is a square modulo p = 2^255 - 19, or 0. The Jacobi symbol says it without a root.
oncurve: jsr squares
        ldx #31
@y:     lda HB,x
        sta FA,x
        dex
        bpl @y
        lda FA+31
        and #$7f
        sta FA+31
        jsr copyab
        jsr fmul        ; FA = y y
        jsr copyab
        ldx #31
@d:     lda FA,x
        sta YY,x
        lda curved,x
        sta FA,x
        dex
        bpl @d
        jsr fmul        ; FA = d y y
        lda #1          ; + 1
        jsr fsmall
        ldx #0          ; FB = y y - 1
        sec
        lda #1
        sta t0
@minus: lda YY,x
        sbc t0
        sta FB,x
        stz t0
        inx
        txa
        eor #32
        bne @minus
        bcs @pos
        lda FB          ; below 0: it was 0, so it is 2^256 - 1 now, which is 38 too much
        sbc #37
        sta FB
@pos:   jsr fmul
        jsr freduce
        lda FA          ; 0 is a square
        ldx #31
@or:    ora FA,x
        dex
        bne @or
        tax
        beq @yes
        ldx #31
@load:  lda FA,x
        sta T,x
        lda prime,x
        sta T+32,x
        dex
        bpl @load
        jmp jacobi
@yes:   sec
        rts
copyab: ldx #31
@copy:  lda FA,x
        sta FB,x
        dex
        bpl @copy
        rts
fsmall: clc             ; FA = FA + A, and what does not fit comes back as 38 times as much
@again: adc FA
        sta FA
        ldx #0
        bcc @rts
@carry: inx
        cpx #32
        bcs @over
        inc FA,x
        beq @carry
@rts:   rts
@over:  lda #38
        bra fsmall
fmul:   ldx #31         ; FA = FA * FB modulo 2^256 - 38
@zero:  stz T,x
        dex
        bpl @zero
        lda #32
        sta n
        stz i
@rows:  ldx i
        lda FA,x
        jsr row
        ldx i
        lda T-1
        sta OUT,x
        inx
        stx i
        cpx #32
        bcc @rows
        ldx #31
@fold:  lda T,x         ; the upper half times 38 onto the lower one
        sta FB,x
        lda OUT,x
        sta T,x
        dex
        bpl @fold
        lda #38
        jsr row         ; leaves the result at T-1, with its top byte at T+31
        ldx #31
@copy:  lda T-1,x
        sta FA,x
        dex
        bpl @copy
        ldx T+31        ; at most 38: 38 times it once more
        beq @rts
@add:   lda #38
        phx
        jsr fsmall
        plx
        dex
        bne @add
@rts:   rts
freduce: jsr @once      ; below 2^256, so p can be in it twice
@once:  sec             ; and equal to p is 0
        ldx #0
@sub:   lda FA,x
        sbc prime,x
        sta OUT,x
        inx
        txa
        eor #32
        bne @sub
        bcc @less
        ldx #31
@copy:  lda OUT,x
        sta FA,x
        dex
        bpl @copy
@less:  rts

; the Jacobi symbol (T / T+32): carry set if it is 1
.macro SYMBOL p, q, here, sub, other
        .local even, odd, less, greater, same, cmploop
here:   lda q           ; 2 is a square modulo q if q is 1 or 7 modulo 8
        lsr a
        eor q
        and #2
        sta nf
even:   lda p
        lsr a
        bcs odd
        lsr p+31
        .repeat 31, k
        ror p+30-k
        .endrepeat
        lda nf
        eor sign
        sta sign
        bra even
odd:    ldx #31
cmploop: lda p,x
        cmp q,x
        bne less
        dex
        bpl cmploop
        jmp equal
less:   bcs greater
        lda p           ; both 3 modulo 4: turning them around changes the sign
        and q
        and #2
        eor sign
        sta sign
        jmp other
greater:
sub:    sec
        .repeat 32, k
        lda p+k
        sbc q+k
        sta p+k
        .endrepeat
        jmp here
.endmacro
jacobi: stz sign
        SYMBOL T, T+32, upper1, sub1, sub2
        SYMBOL T+32, T, upper2, sub2, sub1
equal:  lda sign
        cmp #1          ; carry clear if the sign is +
        bcc @yes
        clc
        rts
@yes:   sec
        rts
prime:  .byte $ed, $ff, $ff, $ff, $ff, $ff, $ff, $ff, $ff, $ff, $ff, $ff, $ff, $ff, $ff, $ff
        .byte $ff, $ff, $ff, $ff, $ff, $ff, $ff, $ff, $ff, $ff, $ff, $ff, $ff, $ff, $ff, $7f
curved: .byte $a3, $78, $59, $13, $ca, $4d, $eb, $75, $ab, $d8, $41, $41, $4d, $0a, $70, $00
        .byte $98, $e8, $79, $77, $79, $40, $c7, $8c, $73, $fe, $6f, $2b, $ee, $6c, $03, $52
shak:
        .byte $98, $2f, $8a, $42, $91, $44, $37, $71, $cf, $fb, $c0, $b5, $a5, $db, $b5, $e9
        .byte $5b, $c2, $56, $39, $f1, $11, $f1, $59, $a4, $82, $3f, $92, $d5, $5e, $1c, $ab
        .byte $98, $aa, $07, $d8, $01, $5b, $83, $12, $be, $85, $31, $24, $c3, $7d, $0c, $55
        .byte $74, $5d, $be, $72, $fe, $b1, $de, $80, $a7, $06, $dc, $9b, $74, $f1, $9b, $c1
        .byte $c1, $69, $9b, $e4, $86, $47, $be, $ef, $c6, $9d, $c1, $0f, $cc, $a1, $0c, $24
        .byte $6f, $2c, $e9, $2d, $aa, $84, $74, $4a, $dc, $a9, $b0, $5c, $da, $88, $f9, $76
        .byte $52, $51, $3e, $98, $6d, $c6, $31, $a8, $c8, $27, $03, $b0, $c7, $7f, $59, $bf
        .byte $f3, $0b, $e0, $c6, $47, $91, $a7, $d5, $51, $63, $ca, $06, $67, $29, $29, $14
        .byte $85, $0a, $b7, $27, $38, $21, $1b, $2e, $fc, $6d, $2c, $4d, $13, $0d, $38, $53
        .byte $54, $73, $0a, $65, $bb, $0a, $6a, $76, $2e, $c9, $c2, $81, $85, $2c, $72, $92
        .byte $a1, $e8, $bf, $a2, $4b, $66, $1a, $a8, $70, $8b, $4b, $c2, $a3, $51, $6c, $c7
        .byte $19, $e8, $92, $d1, $24, $06, $99, $d6, $85, $35, $0e, $f4, $70, $a0, $6a, $10
        .byte $16, $c1, $a4, $19, $08, $6c, $37, $1e, $4c, $77, $48, $27, $b5, $bc, $b0, $34
        .byte $b3, $0c, $1c, $39, $4a, $aa, $d8, $4e, $4f, $ca, $9c, $5b, $f3, $6f, $2e, $68
        .byte $ee, $82, $8f, $74, $6f, $63, $a5, $78, $14, $78, $c8, $84, $08, $02, $c7, $8c
        .byte $fa, $ff, $be, $90, $eb, $6c, $50, $a4, $f7, $a3, $f9, $be, $f2, $78, $71, $c6
shah:
        .byte $67, $e6, $09, $6a, $85, $ae, $67, $bb, $72, $f3, $6e, $3c, $3a, $f5, $4f, $a5
        .byte $7f, $52, $0e, $51, $8c, $68, $05, $9b, $ab, $d9, $83, $1f, $19, $cd, $e0, $5b

; ---------------------------------------------------------------- where each sBPF instruction goes, by its first byte
low:    .word nothing, nothing, nothing, nothing, add32i, ja, nothing, add64i   ; 00
        .word nothing, nothing, nothing, nothing, add32r, nothing, nothing, add64r   ; 08
        .word nothing, nothing, nothing, nothing, sub32i, jeq64i, jeq32i, sub64i   ; 10
        .word lddw, nothing, nothing, nothing, sub32r, jeq64r, jeq32r, sub64r   ; 18
        .word nothing, nothing, nothing, nothing, mul32i, jgt64i, jgt32i, mul64i   ; 20
        .word nothing, nothing, nothing, nothing, mul32r, jgt64r, jgt32r, mul64r   ; 28
        .word nothing, nothing, nothing, nothing, div32i, jge64i, jge32i, div64i   ; 30
        .word nothing, nothing, nothing, nothing, div32r, jge64r, jge32r, div64r   ; 38
        .word nothing, nothing, nothing, nothing, or32i, jset64i, jset32i, or64i   ; 40
        .word nothing, nothing, nothing, nothing, or32r, jset64r, jset32r, or64r   ; 48
        .word nothing, nothing, nothing, nothing, and32i, jne64i, jne32i, and64i   ; 50
        .word nothing, nothing, nothing, nothing, and32r, jne64r, jne32r, and64r   ; 58
        .word nothing, ldx4, st4, stx4, lsh32i, jsgt64i, jsgt32i, lsh64i   ; 60
        .word nothing, ldx2, st2, stx2, lsh32r, jsgt64r, jsgt32r, lsh64r   ; 68
        .word nothing, ldx1, st1, stx1, rsh32i, jsge64i, jsge32i, rsh64i   ; 70
        .word nothing, ldx8, st8, stx8, rsh32r, jsge64r, jsge32r, rsh64r   ; 78
upper:  .word nothing, nothing, nothing, nothing, neg32, call, nothing, neg64   ; 80
        .word nothing, nothing, nothing, nothing, nothing, callx, nothing, nothing   ; 88
        .word nothing, nothing, nothing, nothing, mod32i, exit, nothing, mod64i   ; 90
        .word nothing, nothing, nothing, nothing, mod32r, nothing, nothing, mod64r   ; 98
        .word nothing, nothing, nothing, nothing, xor32i, jlt64i, jlt32i, xor64i   ; a0
        .word nothing, nothing, nothing, nothing, xor32r, jlt64r, jlt32r, xor64r   ; a8
        .word nothing, nothing, nothing, nothing, mov32i, jle64i, jle32i, mov64i   ; b0
        .word nothing, nothing, nothing, nothing, mov32r, jle64r, jle32r, mov64r   ; b8
        .word nothing, nothing, nothing, nothing, ars32i, jslt64i, jslt32i, ars64i   ; c0
        .word nothing, nothing, nothing, nothing, ars32r, jslt64r, jslt32r, ars64r   ; c8
        .word nothing, nothing, nothing, nothing, le, jsle64i, jsle32i, nothing   ; d0
        .word nothing, nothing, nothing, nothing, be, jsle64r, jsle32r, nothing   ; d8
        .word nothing, nothing, nothing, nothing, nothing, nothing, nothing, nothing   ; e0
        .word nothing, nothing, nothing, nothing, nothing, nothing, nothing, nothing   ; e8
        .word nothing, nothing, nothing, nothing, nothing, nothing, nothing, nothing   ; f0
        .word nothing, nothing, nothing, nothing, nothing, nothing, nothing, nothing   ; f8

ending: .res $fffa-ending
        .word reset, reset, reset
