/-
  The pool program: one coin, one pool, no operator, and no way to take the liquidity out.
  What its numbers mean and what follows from them: `Pool/Rules.lean`.

  Instructions (first byte of the data):
    0 open(bump, lamports)        creator(signer) pool(signer, new) mint vault
                                  the SOL and the coins are already in the pool account and the vault
    1 buy(lamports, minCoins)     buyer(signer) pool authority mint vault buyerCoins tokenProgram systemProgram
    2 sell(coins, minLamports)    seller(signer) pool mint vault sellerCoins tokenProgram
    3 claimCreator                pool creator          (anybody may send it)
    4 claimPad                    pool pad              (anybody may send it)

  The pool account (136 bytes, owned by this program):
    [0] 1 = in use   [1] bump of the vault's authority
    [8] mint   [40] vault   [72] creator
    [104] rSol   [112] rTok   [120] fees for the creator   [128] fees for the platform
-/
import LeanSVM
import Pool.Rules

open LeanSVM LeanSVM.Math LeanSVM.CPI

namespace Pool.Program

abbrev tag : UInt32 := 0x6c6f6f70 -- "pool"
abbrev supply : UInt64 := 1000000000000000

abbrev oMint : UInt64 := 8
abbrev oVault : UInt64 := 40
abbrev oCreator : UInt64 := 72
abbrev oSol : UInt64 := 104
abbrev oTok : UInt64 := 112
abbrev oCreatorFees : UInt64 := 120
abbrev oPadFees : UInt64 := 128
abbrev poolSize : UInt64 := 136

/-- The numbers of a trade: the pool after it, the coins or SOL of the other side, and the two fee shares. -/
structure Quote where
  rSol : UInt64
  rTok : UInt64
  out : UInt64
  creator : UInt64
  pad : UInt64

@[inline] def quoteBuy (rSol rTok lamports : UInt64) : SolanaM Quote := do
  let fee := lamports / 100
  let net := lamports - fee
  let rSol' ← checkedAdd64 rSol net
  let coins ← mulDiv64 net rTok rSol'
  let rTok' ← checkedSub64 rTok coins
  SolanaM.require (coins > 0) Err.invalidArgument
  return ⟨rSol', rTok', coins, fee - fee / 5, fee / 5⟩

@[inline] def quoteSell (rSol rTok coins : UInt64) : SolanaM Quote := do
  let rTok' ← checkedAdd64 rTok coins
  SolanaM.require (rTok' <= supply) Err.insufficientFunds
  let gross ← mulDiv64 coins rSol rTok'
  let rSol' ← checkedSub64 rSol gross
  let fee := gross / 100
  return ⟨rSol', rTok', gross - fee, fee - fee / 5, fee / 5⟩

@[inline] def requireTokenOwned (acc : AccountView) : SolanaM Unit := do
  let k := AccountView.ownerPtr acc
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require (w0 == TOKEN_PROG_W0 && w1 == TOKEN_PROG_W1 &&
                   w2 == TOKEN_PROG_W2 && w3 == TOKEN_PROG_W3) Err.illegalOwner

/-- The pool account is ours, in use and writable. -/
@[noinline] def requirePool (pool : AccountView) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup pool
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pool) == poolSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 pool 0) == 1) Err.uninitializedAccount

/-- `acc` is the account whose address the pool keeps at `off`. -/
@[noinline] def requireKept (pool acc : AccountView) (off : UInt64) : SolanaM Unit := do
  AccountView.requireNonDup acc
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool + off) (AccountView.keyPtr acc)) Err.invalidAccountData

@[noinline] def openPool (creator : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 10) Err.invalidInstructionData
  let pool ← AccountView.nextCursor creator
  let mint  ← AccountView.nextCursor pool
  let vault ← AccountView.nextCursor mint
  AccountView.requireNonDup pool
  AccountView.requireNonDup mint
  AccountView.requireNonDup vault
  SolanaM.require (← AccountView.isSigner creator) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isSigner pool) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pool) == poolSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 pool 0) == 0) Err.accountAlreadyInitialized
  -- the coin: all 1,000,000,000 exist, 6 decimals, and nobody can make more or freeze any
  requireTokenOwned mint
  SolanaM.require ((← AccountView.dataLen mint) == 82) Err.invalidAccountData
  let m := AccountView.dataPtr mint
  SolanaM.require ((← loadU32 m 0) == 0) Err.invalidAccountData
  SolanaM.require ((← loadU64 m 36) == supply) Err.invalidAccountData
  SolanaM.require ((← loadU8 m 44) == 6) Err.invalidAccountData
  SolanaM.require ((← loadU8 m 45) == 1) Err.invalidAccountData
  SolanaM.require ((← loadU32 m 46) == 0) Err.invalidAccountData
  -- the vault: what it holds is the pool's side of the coins, and only this program can move them
  requireTokenOwned vault
  SolanaM.require ((← AccountView.dataLen vault) == 165) Err.invalidAccountData
  let v := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq v (AccountView.keyPtr mint)) Err.invalidAccountData
  let coins ← loadU64 v 64
  SolanaM.require (coins > 0) Err.insufficientFunds
  SolanaM.require (coins <= supply) Err.invalidAccountData
  SolanaM.require ((← loadU32 v 72) == 0) Err.invalidAccountData
  SolanaM.require ((← loadU8 v 108) == 1) Err.invalidAccountData
  SolanaM.require ((← loadU32 v 129) == 0) Err.invalidAccountData
  -- the SOL: in the pool account already, on top of its deposit
  let lamports ← loadU64 ixPtr 2
  SolanaM.require (lamports > 0) Err.invalidArgument
  SolanaM.require ((← AccountView.lamports pool) > lamports) Err.insufficientFunds
  let bump ← loadU8 ixPtr 1
  let buf ← stackAlloc 88
  storeU32 buf 0 tag
  storeU8  buf 4 bump
  storeU64 buf 8  buf
  storeU64 buf 16 4
  storeU64 buf 24 (AccountView.keyPtr pool)
  storeU64 buf 32 32
  storeU64 buf 40 (buf + 4)
  storeU64 buf 48 1
  let rc ← createProgramAddress (buf + 8) 3 progId (buf + 56)
  SolanaM.require (rc == 0) Err.invalidArgument
  SolanaM.require (← pubkeyEq (v + 32) (buf + 56)) Err.illegalOwner
  let c := AccountView.dataPtr pool
  AccountView.writeDataU8 pool 0 1
  AccountView.writeDataU8 pool 1 bump
  pubkeyCopy (c + oMint) (AccountView.keyPtr mint)
  pubkeyCopy (c + oVault) (AccountView.keyPtr vault)
  pubkeyCopy (c + oCreator) (AccountView.keyPtr creator)
  AccountView.writeDataU64 pool oSol lamports
  AccountView.writeDataU64 pool oTok coins
  AccountView.writeDataU64 pool oCreatorFees 0
  AccountView.writeDataU64 pool oPadFees 0

/-- Write the pool after a trade. -/
@[inline] def keep (pool : AccountView) (q : Quote) : SolanaM Unit := do
  let cf ← AccountView.readDataU64 pool oCreatorFees
  let pf ← AccountView.readDataU64 pool oPadFees
  let cf' ← checkedAdd64 cf q.creator
  let pf' ← checkedAdd64 pf q.pad
  AccountView.writeDataU64 pool oSol q.rSol
  AccountView.writeDataU64 pool oTok q.rTok
  AccountView.writeDataU64 pool oCreatorFees cf'
  AccountView.writeDataU64 pool oPadFees pf'

@[noinline] def buy (buyer : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 17) Err.invalidInstructionData
  let pool   ← AccountView.nextCursor buyer
  let auth    ← AccountView.nextCursor pool
  let mint    ← AccountView.nextCursor auth
  let vault   ← AccountView.nextCursor mint
  let coins   ← AccountView.nextCursor vault
  let tokProg ← AccountView.nextCursor coins
  let sysProg ← AccountView.nextCursor tokProg
  SolanaM.require (← AccountView.isSigner buyer) Err.missingRequiredSignature
  requirePool pool progId
  requireKept pool mint oMint
  requireKept pool vault oVault
  AccountView.requireNonDup auth
  AccountView.requireNonDup coins
  AccountView.requireNonDup tokProg
  AccountView.requireNonDup sysProg
  checkTokenProg tokProg
  checkSystemProg sysProg
  let lamports ← loadU64 ixPtr 1
  let minCoins ← loadU64 ixPtr 9
  let q ← quoteBuy (← AccountView.readDataU64 pool oSol) (← AccountView.readDataU64 pool oTok) lamports
  SolanaM.require (q.out >= minCoins) Err.invalidArgument
  systemTransfer sysProg buyer pool lamports
  let bump ← AccountView.readDataU8 pool 1
  tokenTransferCheckedSigned tokProg vault mint coins auth q.out 6 tag (AccountView.keyPtr pool) bump
  keep pool q

/-- Move lamports out of the pool account. -/
@[inline] def payOut (pool to : AccountView) (lamports : UInt64) : SolanaM Unit := do
  let a ← checkedSub64 (← AccountView.lamports pool) lamports Err.insufficientFunds
  let b ← checkedAdd64 (← AccountView.lamports to) lamports
  AccountView.setLamports pool a
  AccountView.setLamports to b

@[noinline] def sell (seller : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 17) Err.invalidInstructionData
  let pool   ← AccountView.nextCursor seller
  let mint    ← AccountView.nextCursor pool
  let vault   ← AccountView.nextCursor mint
  let coins   ← AccountView.nextCursor vault
  let tokProg ← AccountView.nextCursor coins
  SolanaM.require (← AccountView.isSigner seller) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable seller) Err.invalidAccountData
  requirePool pool progId
  requireKept pool mint oMint
  requireKept pool vault oVault
  AccountView.requireNonDup coins
  AccountView.requireNonDup tokProg
  checkTokenProg tokProg
  let amount ← loadU64 ixPtr 1
  let minLamports ← loadU64 ixPtr 9
  SolanaM.require (amount > 0) Err.invalidArgument
  let q ← quoteSell (← AccountView.readDataU64 pool oSol) (← AccountView.readDataU64 pool oTok) amount
  SolanaM.require (q.out >= minLamports) Err.invalidArgument
  tokenTransferChecked tokProg coins mint vault seller amount 6
  payOut pool seller q.out
  keep pool q

/-- Pay the fees kept at `off` to `to` and set them to zero. -/
@[noinline] def claim (pool to : AccountView) (off : UInt64) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable to) Err.invalidAccountData
  let fees ← loadU64 (AccountView.dataPtr pool) off
  payOut pool to fees
  storeU64 (AccountView.dataPtr pool) off 0

@[inline] def requirePad (acc : AccountView) : SolanaM Unit := do
  AccountView.requireNonDup acc
  let k := AccountView.keyPtr acc
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require (w0 == 0x621f9cafe0b4eb7c && w1 == 0x2cd186b683bc2db3 && w2 == 0xd9d482e82e6ec593 && w3 == 0x3f50c370854e737d) Err.invalidAccountData

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    openPool a0 progId ix.ptr ix.len
  else if op == 1 then
    SolanaM.require (n >= 8) Err.notEnoughAccountKeys
    buy a0 progId ix.ptr ix.len
  else if op == 2 then
    SolanaM.require (n >= 6) Err.notEnoughAccountKeys
    sell a0 progId ix.ptr ix.len
  else if op == 3 then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    requirePool a0 progId
    let creator ← AccountView.nextCursor a0
    requireKept a0 creator oCreator
    claim a0 creator oCreatorFees
  else if op == 4 then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    requirePool a0 progId
    let pad ← AccountView.nextCursor a0
    requirePad pad
    claim a0 pad oPadFees
  else
    SolanaM.fail Err.invalidInstructionData

end Pool.Program
