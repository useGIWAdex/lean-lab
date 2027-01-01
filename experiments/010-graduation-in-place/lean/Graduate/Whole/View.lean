/- What the chain shows about a coin, and the same thing as a `State` of `Graduate/Rules.lean`. -/
import Graduate.Whole.Pay
open LeanSVM LeanSVM.Verify Graduate.Rules
namespace Graduate.Whole

/-- The stage, as the program writes it into the account at 2. -/
def stageByte : Bool → UInt8
  | false => 1
  | true => 0

theorem gap_word (p : Bool) : ((stageByte p).toUInt64 * Program.gapCoins).toNat = gapTok p := by cases p <;> decide
theorem least_word (p : Bool) : ((stageByte p).toUInt64 * Program.stopCoins).toNat = minTok p := by cases p <;> decide

/-- The curve account `k` and its vault on chain `c` hold the numbers of `s`.
`rent` is the deposit the curve account was opened with; it is not part of the coin's money. -/
structure Shows (c : Chain) (progId k : Pubkey) (rent : Nat) (s : State) : Prop where
  rentPos : 0 < rent
  stage : ∀ a, c.accts k = some a → byteArrayRead a.data 2 = stageByte s.pool
  curve : ∃ a, c.accts k = some a ∧ a.owner = progId ∧ a.data.size = 136 ∧ byteArrayRead a.data 0 = 1 ∧
    (byteArrayReadU64 a.data 104).toNat = s.vSol ∧ (byteArrayReadU64 a.data 112).toNat = s.vTok ∧
    (byteArrayReadU64 a.data 120).toNat = s.creatorFees ∧ (byteArrayReadU64 a.data 128).toNat = s.padFees ∧
    a.lamports.toNat = rent + s.sol ∧
    ∃ v, c.accts (byteArrayReadPubkey a.data 40) = some v ∧ v.data.size = 165 ∧ v.splAmount.toNat = s.vault

/-- `a` is an account of the token program that holds the coin `mint`. -/
def Holds (mint : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = splTokenProgId ∧ a.data.size = 165 ∧ byteArrayReadPubkey a.data 0 = mint

/-- What the token program itself keeps true of a coin of which `SUPPLY` exist and nobody can make more
(`launch` checks both): two different accounts never hold more than that together, and an account of a coin that
is not wrapped SOL is not marked as wrapped SOL. This program relies on this; it does not prove it. -/
structure CoinFacts (c : Chain) (mint : Pubkey) : Prop where
  cap : ∀ k₁ k₂ a₁ a₂, k₁ ≠ k₂ → c.accts k₁ = some a₁ → c.accts k₂ = some a₂ → Holds mint a₁ → Holds mint a₂ →
    a₁.splAmount.toNat + a₂.splAmount.toNat ≤ SUPPLY
  plain : ∀ k a, c.accts k = some a → Holds mint a → a.splIsNative = 0

/-- `CoinFacts` for the coin of the curve at `k` (its mint is written in the curve account, at 8). -/
def Coin (c : Chain) (k : Pubkey) : Prop := CoinFacts c (byteArrayReadPubkey (c.acctOrEmpty k).data 8)

theorem u64_same {x y : ByteArray} {o : Nat} (h : ∀ i, o ≤ i → i < o + 8 → byteArrayRead x i = byteArrayRead y i) :
    byteArrayReadU64 x o = byteArrayReadU64 y o := by
  unfold byteArrayReadU64 byteArrayReadU32
  rw [h o (by omega) (by omega), h (o+1) (by omega) (by omega), h (o+2) (by omega) (by omega), h (o+3) (by omega) (by omega),
    h (o+4) (by omega) (by omega), h (o+5) (by omega) (by omega), h (o+6) (by omega) (by omega), h (o+7) (by omega) (by omega)]

theorem u32_same {x y : ByteArray} {o : Nat} (h : ∀ i, o ≤ i → i < o + 4 → byteArrayRead x i = byteArrayRead y i) :
    byteArrayReadU32 x o = byteArrayReadU32 y o := by
  unfold byteArrayReadU32
  rw [h o (by omega) (by omega), h (o+1) (by omega) (by omega), h (o+2) (by omega) (by omega), h (o+3) (by omega) (by omega)]

theorem pubkey_same {x y : ByteArray} {o : Nat} (h : ∀ i, o ≤ i → i < o + 32 → byteArrayRead x i = byteArrayRead y i) :
    byteArrayReadPubkey x o = byteArrayReadPubkey y o := by
  unfold byteArrayReadPubkey
  rw [u64_same fun i _ _ => h i (by omega) (by omega), u64_same fun i _ _ => h i (by omega) (by omega),
    u64_same fun i _ _ => h i (by omega) (by omega), u64_same fun i _ _ => h i (by omega) (by omega)]

/-- A word of an account's data, read from the program's memory. -/
theorem word_of_bytes {m : SvmState} {p : Ptr} {d : ByteArray} {o : Nat} (fit : o + 8 ≤ d.size) (nw : p.toNat + o + 8 ≤ 2 ^ 64)
    (bytes : ∀ i, i < d.size → m.mem (p + UInt64.ofNat i) = byteArrayRead d i) :
    m.readU64 (p + UInt64.ofNat o) = byteArrayReadU64 d o := by
  rw [← byteArrayReadU64_readByteArray m p d.size o fit nw]
  apply u64_same
  intro i _ _
  rw [byteArrayRead_readByteArray _ _ _ _ (by omega)]
  exact bytes i (by omega)

/-- An address inside an account's data, read from the program's memory. -/
theorem address_of_bytes {m : SvmState} {p : Ptr} {d : ByteArray} {o : Nat} (fit : o + 32 ≤ d.size) (nw : p.toNat + d.size < 2 ^ 64)
    (bytes : ∀ i, i < d.size → m.mem (p + UInt64.ofNat i) = byteArrayRead d i) :
    readPubkey m (p + UInt64.ofNat o) = byteArrayReadPubkey d o := by
  rw [← byteArrayReadPubkey_readByteArray m p d.size o fit nw]
  apply pubkey_same
  intro i _ _
  rw [byteArrayRead_readByteArray _ _ _ _ (by omega)]
  exact bytes i (by omega)

end Graduate.Whole
