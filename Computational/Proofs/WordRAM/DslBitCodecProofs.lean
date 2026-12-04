/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.Spec.SortCodec  -- proof-setup: allow-public-import
public import Computational.Proofs.MainSecurity.BitCodecProofs  -- proof-setup: allow-public-import

/-!
# Lawfulness and length bounds for the `ReductionDsl` bit codecs

Proves `LawfulBitCodec` for every codec of `Computational/Specifications/MainSecurity/DslBitCodec.lean`
(the structural `Ty.bitCodec` by induction on `Ty`, given lawful sort codecs), and length bounds:

* `Ty.encode_length_le`: for a type built from `base / unit / bool / nat / opt / prod / sum` (no
  `list`, no `tbl`), `(encode x).length ≤ t.nodes * (K + 2) * (B + 1)` whenever `t.Fits B x` and
  every sort occurring in `t` satisfies `len ≤ K * (sz + 1)`.
* `atomic_encode_length_le`: every fixed-width sort of `atomicSig ℓ Pt` (all except `ghostSt`,
  `binSt`, and `pt` unless its codec has bounded length) satisfies `len ≤ atomicK s * (sz + 1)`
  where `atomicK (pbytes w) = atomicK (bytes w) = 9 * w + 2` and `atomicK s = 512` otherwise.
-/

public section

namespace Computational.Proofs.WordRAM.DslBitCodecProofs

set_option autoImplicit false

/-! ## 0. Proof-side structural codec (`Ty.NoTbl`, `Ty.bitCodec`)

Moved here from the trusted `Wire/BitCodec.lean` at `bf4b7760759` (where they were already marked
proof-side only); the trusted `SortCodec.lean` drops them. -/

open _root_.ReductionDsl (Sig Ty SigCodec atomicSig AtomicSort bits)
open _root_.MainSecurity (BitCodec instBitCodecUnit instBitCodecBool instBitCodecNat instBitCodecOption
  instBitCodecProd instBitCodecSum instBitCodecList)

/-- `t` contains no `tbl`. -/
@[expose] def _root_.ReductionDsl.Ty.NoTbl {S : Sig} : Ty S → Prop
  | .base _ | .unit | .bool | .nat => True
  | .opt t | .list t => t.NoTbl
  | .prod t u | .sum t u => t.NoTbl ∧ u.NoTbl
  | .tbl _ => False

/-- Structural bit codec of a table-free type (proof-side only). -/
@[expose, instance_reducible]
def _root_.ReductionDsl.Ty.bitCodec {S : Sig} [SigCodec S] :
    (t : Ty S) → t.NoTbl → BitCodec t.denote
  | .base b, _ => SigCodec.codec b
  | .unit, _ => instBitCodecUnit
  | .bool, _ => instBitCodecBool
  | .nat, _ => instBitCodecNat
  | .opt t, h => @instBitCodecOption _ (t.bitCodec h)
  | .prod t u, h => @instBitCodecProd _ _ (t.bitCodec h.1) (u.bitCodec h.2)
  | .sum t u, h => @instBitCodecSum _ _ (t.bitCodec h.1) (u.bitCodec h.2)
  | .list t, h => @instBitCodecList _ (t.bitCodec h)
  | .tbl _, h => h.elim

open _root_.MainSecurity (BitCodec LawfulBitCodec natToBits instBitCodecUnit instBitCodecBool
  instBitCodecNat instBitCodecOption instBitCodecProd instBitCodecSum instBitCodecList
  instBitCodecVector instBitCodecEmpty instBitCodecUInt32 instBitCodecParty instBitCodecPublicKey
  instBitCodecIdentityKey instBitCodecPrivateKey instBitCodecKeyPair instBitCodecChainKey
  instBitCodecMessageKeyGenerator instBitCodecSenderChain instBitCodecReceiverChain
  instBitCodecSessionState instBitCodecGhostState instBitCodecEpochGhost instBitCodecBinState
  instSigCodecAtomic)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_unit lawfulBitCodec_bool
  lawfulBitCodec_nat lawfulBitCodec_fin lawfulBitCodec_bitVec lawfulBitCodec_option
  lawfulBitCodec_prod lawfulBitCodec_sum lawfulBitCodec_list lawfulBitCodec_vector lawfulBitCodec_uint8
  encode_bitVec_length encodeList)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair ChainKey
  MessageKeyGenerator SenderChain ReceiverChain SessionState GhostState)
open CryptoVerification.E2E (EpochGhost BinState)

/-! ## 1. Lawfulness -/

theorem lawfulBitCodec_via {α β : Type} [BitCodec α] (f : β → α) (g : α → β)
    (hgf : ∀ x, g (f x) = x) (hα : LawfulBitCodec α) :
    @LawfulBitCodec β (MainSecurity.BitCodec.via f g) := by
  intro x rest
  change (BitCodec.decode (α := α) (BitCodec.encode (f x) ++ rest)).map
    (fun (a, r) => (g a, r)) = some (x, rest)
  rw [hα (f x) rest]
  simp [hgf]

theorem lawfulBitCodec_empty : LawfulBitCodec Empty := fun x => x.elim

theorem lawfulBitCodec_uint32 : LawfulBitCodec UInt32 := by
  unfold MainSecurity.instBitCodecUInt32
  exact lawfulBitCodec_via _ _ (fun x => UInt32.ofBitVec_toBitVec x) (lawfulBitCodec_bitVec 32)

theorem lawfulBitCodec_party : LawfulBitCodec Party := by
  unfold MainSecurity.instBitCodecParty
  exact lawfulBitCodec_via _ _ (fun p => by cases p <;> rfl) lawfulBitCodec_bool

theorem lawfulBitCodec_bytes : LawfulBitCodec (List (BitVec 8)) :=
  lawfulBitCodec_list (lawfulBitCodec_bitVec 8)

theorem lawfulBitCodec_publicKey : LawfulBitCodec PublicKey := by
  unfold MainSecurity.instBitCodecPublicKey
  exact lawfulBitCodec_via _ _ (fun _ => rfl) (lawfulBitCodec_vector 32 (lawfulBitCodec_bitVec 8))

theorem lawfulBitCodec_identityKey : LawfulBitCodec IdentityKey := by
  unfold MainSecurity.instBitCodecIdentityKey
  exact lawfulBitCodec_via _ _ (fun _ => rfl) lawfulBitCodec_publicKey

theorem lawfulBitCodec_privateKey : LawfulBitCodec PrivateKey := by
  unfold MainSecurity.instBitCodecPrivateKey
  exact lawfulBitCodec_via _ _ (fun _ => rfl) (lawfulBitCodec_vector 32 (lawfulBitCodec_bitVec 8))

theorem lawfulBitCodec_keyPair : LawfulBitCodec KeyPair := by
  unfold MainSecurity.instBitCodecKeyPair
  exact lawfulBitCodec_via _ _ (fun _ => rfl)
    (lawfulBitCodec_prod lawfulBitCodec_publicKey lawfulBitCodec_privateKey)

theorem lawfulBitCodec_chainKey : LawfulBitCodec ChainKey := by
  unfold MainSecurity.instBitCodecChainKey
  exact lawfulBitCodec_via _ _ (fun _ => rfl)
    (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) (lawfulBitCodec_bitVec 32))

theorem lawfulBitCodec_messageKeyGenerator : LawfulBitCodec MessageKeyGenerator := by
  unfold MainSecurity.instBitCodecMessageKeyGenerator
  exact lawfulBitCodec_via _ _ (fun _ => rfl)
    (lawfulBitCodec_prod lawfulBitCodec_bytes (lawfulBitCodec_bitVec 32))

theorem lawfulBitCodec_senderChain : LawfulBitCodec SenderChain := by
  unfold MainSecurity.instBitCodecSenderChain
  exact lawfulBitCodec_via _ _ (fun _ => rfl)
    (lawfulBitCodec_prod lawfulBitCodec_keyPair lawfulBitCodec_chainKey)

theorem lawfulBitCodec_receiverChain : LawfulBitCodec ReceiverChain := by
  unfold MainSecurity.instBitCodecReceiverChain
  exact lawfulBitCodec_via _ _ (fun _ => rfl)
    (lawfulBitCodec_prod lawfulBitCodec_publicKey
      (lawfulBitCodec_prod (lawfulBitCodec_option lawfulBitCodec_chainKey)
        (lawfulBitCodec_list lawfulBitCodec_messageKeyGenerator)))

theorem lawfulBitCodec_sessionState {PQ : Type} [BitCodec PQ] (hPQ : LawfulBitCodec PQ) :
    LawfulBitCodec (SessionState PQ) := by
  unfold MainSecurity.instBitCodecSessionState
  exact lawfulBitCodec_via _ _ (fun _ => rfl)
    (lawfulBitCodec_prod (lawfulBitCodec_bitVec 32)
      (lawfulBitCodec_prod lawfulBitCodec_identityKey
        (lawfulBitCodec_prod (lawfulBitCodec_option lawfulBitCodec_identityKey)
          (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256)
            (lawfulBitCodec_prod (lawfulBitCodec_bitVec 32)
              (lawfulBitCodec_prod (lawfulBitCodec_option lawfulBitCodec_senderChain)
                (lawfulBitCodec_prod (lawfulBitCodec_list lawfulBitCodec_receiverChain)
                  (lawfulBitCodec_prod lawfulBitCodec_bool hPQ))))))))

theorem lawfulBitCodec_ghostState {PQ : Type} [BitCodec PQ] (hPQ : LawfulBitCodec PQ) :
    LawfulBitCodec (GhostState PQ) := by
  unfold MainSecurity.instBitCodecGhostState
  exact lawfulBitCodec_via _ _ (fun _ => rfl)
    (lawfulBitCodec_prod lawfulBitCodec_party
      (lawfulBitCodec_prod (lawfulBitCodec_sessionState hPQ)
        (lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_list lawfulBitCodec_nat))))

theorem lawfulBitCodec_epochGhost : LawfulBitCodec EpochGhost := by
  unfold MainSecurity.instBitCodecEpochGhost
  exact lawfulBitCodec_via _ _ (fun _ => rfl)
    (lawfulBitCodec_prod lawfulBitCodec_nat
      (lawfulBitCodec_list (lawfulBitCodec_prod lawfulBitCodec_publicKey lawfulBitCodec_nat)))

theorem lawfulBitCodec_binState : LawfulBitCodec BinState := by
  unfold MainSecurity.instBitCodecBinState
  exact lawfulBitCodec_via _ _ (fun _ => rfl)
    (lawfulBitCodec_prod lawfulBitCodec_party
      (lawfulBitCodec_prod lawfulBitCodec_bytes lawfulBitCodec_epochGhost))

/-- Every sort codec of `S` is lawful. -/
@[expose] def SigCodec.Lawful (S : Sig) [SigCodec S] : Prop :=
  ∀ b, @LawfulBitCodec (S.den b) (SigCodec.codec b)

/-- **The structural codec is lawful** whenever the sort codecs are. -/
theorem Ty.lawful_bitCodec {S : Sig} [SigCodec S] (hS : SigCodec.Lawful S) :
    ∀ (t : Ty S) (h : t.NoTbl), @LawfulBitCodec t.denote (t.bitCodec h)
  | .base b, _ => hS b
  | .unit, _ => lawfulBitCodec_unit
  | .bool, _ => lawfulBitCodec_bool
  | .nat, _ => lawfulBitCodec_nat
  | .opt t, h => @lawfulBitCodec_option _ (t.bitCodec h) (Ty.lawful_bitCodec hS t h)
  | .prod t u, h => @lawfulBitCodec_prod _ _ (t.bitCodec h.1) (u.bitCodec h.2)
      (Ty.lawful_bitCodec hS t h.1) (Ty.lawful_bitCodec hS u h.2)
  | .sum t u, h => @lawfulBitCodec_sum _ _ (t.bitCodec h.1) (u.bitCodec h.2)
      (Ty.lawful_bitCodec hS t h.1) (Ty.lawful_bitCodec hS u h.2)
  | .list t, h => @lawfulBitCodec_list _ (t.bitCodec h) (Ty.lawful_bitCodec hS t h)
  | .tbl _, h => h.elim

/-- **`atomicSig` is lawful** whenever the group carrier's codec is. -/
theorem atomicSig_lawful (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (hPt : LawfulBitCodec Pt) :
    SigCodec.Lawful (atomicSig ℓ Pt) := by
  intro b
  cases b with
  | pbytes _ => exact lawfulBitCodec_list lawfulBitCodec_uint8
  | pu32 => exact lawfulBitCodec_uint32
  | bytes _ => exact lawfulBitCodec_bytes
  | u8 => exact lawfulBitCodec_bitVec 8
  | u32 => exact lawfulBitCodec_bitVec 32
  | u64 => exact lawfulBitCodec_bitVec 64
  | bv128 => exact lawfulBitCodec_bitVec 128
  | bv256 => exact lawfulBitCodec_bitVec 256
  | bv512 => exact lawfulBitCodec_bitVec 512
  | fin n => exact lawfulBitCodec_fin n
  | pk => exact lawfulBitCodec_publicKey
  | idKey => exact lawfulBitCodec_identityKey
  | plain => exact lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8)
  | pt => exact hPt
  | ghostSt => exact lawfulBitCodec_ghostState lawfulBitCodec_bytes
  | binSt => exact lawfulBitCodec_binState

/-! ## 2. Length bounds -/

/-- `t` is built from `base / unit / bool / nat / opt / prod / sum` only (no `list`, no `tbl`): the
shape of every op `dom` / `cod`. -/
@[expose] def tyFlat {S : Sig} : Ty S → Prop
  | .base _ | .unit | .bool | .nat => True
  | .opt t => tyFlat t
  | .prod t u | .sum t u => tyFlat t ∧ tyFlat u
  | .list _ | .tbl _ => False

/-- Number of type constructors of `t`. -/
@[expose] def tyNodes {S : Sig} : Ty S → ℕ
  | .base _ | .unit | .bool | .nat => 1
  | .opt t | .list t | .tbl t => tyNodes t + 1
  | .prod t u | .sum t u => tyNodes t + tyNodes u + 1

/-- Every sort occurring in `t` satisfies `P`. -/
@[expose] def tyAllBase {S : Sig} (P : S.Base → Prop) : Ty S → Prop
  | .base b => P b
  | .unit | .bool | .nat => True
  | .opt t | .list t | .tbl t => tyAllBase P t
  | .prod t u | .sum t u => tyAllBase P t ∧ tyAllBase P u

theorem tyFlat_noTbl {S : Sig} : ∀ (t : Ty S), tyFlat t → t.NoTbl
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => trivial
  | .opt t, h => tyFlat_noTbl t h
  | .prod t u, h => ⟨tyFlat_noTbl t h.1, tyFlat_noTbl u h.2⟩
  | .sum t u, h => ⟨tyFlat_noTbl t h.1, tyFlat_noTbl u h.2⟩
  | .list _, h => h.elim
  | .tbl _, h => h.elim

theorem tyAllBase_mono {S : Sig} {P Q : S.Base → Prop} (hPQ : ∀ b, P b → Q b) :
    ∀ (t : Ty S), tyAllBase P t → tyAllBase Q t
  | .base b, h => hPQ b h
  | .unit, _ | .bool, _ | .nat, _ => trivial
  | .opt t, h => tyAllBase_mono hPQ t h
  | .list t, h => tyAllBase_mono hPQ t h
  | .tbl t, h => tyAllBase_mono hPQ t h
  | .prod t u, h => ⟨tyAllBase_mono hPQ t h.1, tyAllBase_mono hPQ u h.2⟩
  | .sum t u, h => ⟨tyAllBase_mono hPQ t h.1, tyAllBase_mono hPQ u h.2⟩

/-- Sort `b`'s codec is linear in its block count: `len ≤ K * (sz + 1)`. -/
@[expose] def SortLenLe {S : Sig} [SigCodec S] (K : ℕ) (b : S.Base) : Prop :=
  ∀ x : S.den b, (@BitCodec.encode _ (SigCodec.codec b) x).length ≤ K * (S.sz b x + 1)

theorem SortLenLe.mono {S : Sig} [SigCodec S] {K K' : ℕ} (hK : K ≤ K') {b : S.Base}
    (h : SortLenLe K b) : SortLenLe K' b := fun x =>
  (h x).trans (Nat.mul_le_mul_right _ hK)

theorem natToBits_length_le (n : ℕ) : (natToBits n).length ≤ bits n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [natToBits, bits]
    | succ k =>
      rw [natToBits, List.length_cons]
      have hdiv : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by omega)
      have h1 := ih ((k + 1) / 2) hdiv
      unfold bits at h1 ⊢
      rcases Nat.lt_or_ge (k + 1) 2 with hlt | hge
      · have : (k + 1) / 2 = 0 := by omega
        rw [this] at h1
        simp [natToBits] at h1 ⊢
        have : k = 0 := by omega
        subst this; simp [natToBits]
      · rw [Nat.log_of_one_lt_of_le (by omega) hge]
        omega

theorem flatMap_pair_length (bs : List Bool) :
    (bs.flatMap fun b => [true, b]).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega

theorem encode_nat_length (n : ℕ) : (BitCodec.encode n).length = 2 * (natToBits n).length + 2 := by
  change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length = _
  rw [List.length_append, flatMap_pair_length]; rfl

theorem encode_nat_length_le (n : ℕ) : (BitCodec.encode n).length ≤ 2 * bits n + 2 := by
  rw [encode_nat_length]; have := natToBits_length_le n; omega

theorem flatMap_const_length {α : Type} (f : α → List Bool) (c : ℕ) (hf : ∀ x, (f x).length = c) :
    ∀ l : List α, (l.flatMap f).length = l.length * c
  | [] => by simp
  | x :: xs => by
      rw [List.flatMap_cons, List.length_append, hf, flatMap_const_length f c hf xs,
        List.length_cons]
      ring

theorem encodeList_const_length {α : Type} [BitCodec α] (c : ℕ)
    (hc : ∀ x : α, (BitCodec.encode x).length = c) :
    ∀ l : List α, (BitCodec.encode l).length = l.length * (c + 1) + 1
  | [] => by change ([false] : List Bool).length = ([] : List α).length * (c + 1) + 1; simp
  | x :: xs => by
      have h := encodeList_const_length c hc xs
      change (true :: (BitCodec.encode x ++ encodeList xs)).length = _
      change (encodeList xs).length = _ at h
      rw [List.length_cons, List.length_append, hc, h, List.length_cons]
      ring

theorem encode_vector_const_length {α : Type} [BitCodec α] (c : ℕ)
    (hc : ∀ x : α, (BitCodec.encode x).length = c) (n : ℕ) (v : List.Vector α n) :
    (BitCodec.encode v).length = n * c := by
  change (v.toList.flatMap BitCodec.encode).length = _
  rw [flatMap_const_length _ c hc, List.Vector.toList_length]

/-- **Length of the structural codec on list-free, table-free types.** If every sort in `t` has a
codec of length `≤ K * (sz + 1)`, then a value fitting the block bound `B` encodes in at most
`tyNodes t * (K + 2) * (B + 1)` bits. -/
theorem Ty.encode_length_le {S : Sig} [SigCodec S] (K B : ℕ) :
    ∀ (t : Ty S) (h : t.NoTbl), tyFlat t → tyAllBase (SortLenLe K) t →
      ∀ x : t.denote, t.Fits B x →
        (@BitCodec.encode _ (t.bitCodec h) x).length ≤ tyNodes t * ((K + 2) * (B + 1))
  | .base b, _, _, hK, x, hx => by
      have h1 := hK x
      have h2 : S.sz b x ≤ B := hx
      calc _ ≤ K * (S.sz b x + 1) := h1
        _ ≤ (K + 2) * (B + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = tyNodes (Ty.base b : Ty S) * ((K + 2) * (B + 1)) := by simp [tyNodes]
  | .unit, _, _, _, _, _ => Nat.zero_le _
  | .bool, _, _, _, _, _ => by
      change 1 ≤ 1 * ((K + 2) * (B + 1))
      have : 1 ≤ (K + 2) * (B + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
  | .nat, _, _, _, n, hn => by
      have h1 := encode_nat_length_le n
      have h2 : bits n ≤ B := hn
      change (BitCodec.encode n).length ≤ 1 * ((K + 2) * (B + 1))
      have : 2 * (B + 1) ≤ (K + 2) * (B + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
  | .opt t, h, hf, hK, x, hx => by
      have hM : 1 ≤ (K + 2) * (B + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      cases x with
      | none =>
        change 1 ≤ (tyNodes t + 1) * ((K + 2) * (B + 1))
        nlinarith
      | some a =>
        have ih := Ty.encode_length_le K B t h hf hK a hx
        change (true :: @BitCodec.encode _ (t.bitCodec h) a).length ≤
          (tyNodes t + 1) * ((K + 2) * (B + 1))
        rw [List.length_cons]
        nlinarith
  | .prod t u, h, hf, hK, x, hx => by
      have hM : 1 ≤ (K + 2) * (B + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have ih1 := Ty.encode_length_le K B t h.1 hf.1 hK.1 x.1 hx.1
      have ih2 := Ty.encode_length_le K B u h.2 hf.2 hK.2 x.2 hx.2
      change (@BitCodec.encode _ (t.bitCodec h.1) x.1 ++ @BitCodec.encode _ (u.bitCodec h.2) x.2).length
        ≤ (tyNodes t + tyNodes u + 1) * ((K + 2) * (B + 1))
      rw [List.length_append]
      nlinarith
  | .sum t u, h, hf, hK, x, hx => by
      have hM : 1 ≤ (K + 2) * (B + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      cases x with
      | inl a =>
        have ih := Ty.encode_length_le K B t h.1 hf.1 hK.1 a hx
        change (false :: @BitCodec.encode _ (t.bitCodec h.1) a).length ≤
          (tyNodes t + tyNodes u + 1) * ((K + 2) * (B + 1))
        rw [List.length_cons]
        nlinarith
      | inr b =>
        have ih := Ty.encode_length_le K B u h.2 hf.2 hK.2 b hx
        change (true :: @BitCodec.encode _ (u.bitCodec h.2) b).length ≤
          (tyNodes t + tyNodes u + 1) * ((K + 2) * (B + 1))
        rw [List.length_cons]
        nlinarith
  | .list _, _, hf, _, _, _ => hf.elim
  | .tbl _, h, _, _, _, _ => h.elim

/-! ### Per-sort constants for `atomicSig` -/

/-- Per-sort length constant of `atomicSig`: `9 * w + 2` for `w`-byte-block byte strings, `512`
for every other fixed-width sort (`pt` uses `max 512 KPt` via `atomicSortLenLe_pt`). -/
@[expose] def atomicK : AtomicSort → ℕ
  | .pbytes w | .bytes w => 9 * (w : ℕ) + 2
  | _ => 512

/-- A sort of `atomicSig` other than `ghostSt`, `binSt` and `pt` (the sorts with a linear bound
independent of the codec of `Pt`). -/
@[expose] def atomicFixedWidth : AtomicSort → Prop
  | .ghostSt | .binSt | .pt => False
  | _ => True

theorem bytes_len_bound (w : ℕ+) (n : ℕ) :
    n * 9 + 1 ≤ (9 * (w : ℕ) + 2) * ((n + w - 1) / w + 1) := by
  have hw : 0 < (w : ℕ) := w.pos
  set q := (n + w - 1) / w with hq
  have h1 : n + w - 1 < w * (q + 1) := by
    have := Nat.lt_mul_div_succ (n + w - 1) hw
    rw [hq]; linarith [this]
  have h2 : n ≤ w * q := by
    have : w * (q + 1) = w * q + w := by ring
    omega
  nlinarith

/-- **Fixed-width sorts of `atomicSig` are linear in blocks**: `len ≤ atomicK s * (sz + 1)`. -/
theorem atomicSortLenLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    ∀ s : AtomicSort, atomicFixedWidth s → SortLenLe (S := atomicSig ℓ Pt) (atomicK s) s := by
  intro s hs x
  cases s with
  | pbytes w =>
    have h := encodeList_const_length (α := UInt8) 8 (fun b => by simp) x
    change (BitCodec.encode (α := List UInt8) x).length ≤
      (9 * (w : ℕ) + 2) * ((x.length + w - 1) / w + 1)
    rw [h]; have := bytes_len_bound w x.length; omega
  | bytes w =>
    have h := encodeList_const_length (α := BitVec 8) 8 (fun b => by simp) x
    change (BitCodec.encode (α := List (BitVec 8)) x).length ≤
      (9 * (w : ℕ) + 2) * ((x.length + w - 1) / w + 1)
    rw [h]; have := bytes_len_bound w x.length; omega
  | pu32 =>
    change (BitCodec.encode (α := BitVec 32) x.toBitVec).length ≤ 512 * (1 + 1)
    simp
  | u8 => change (BitCodec.encode (α := BitVec 8) x).length ≤ 512 * (1 + 1); simp
  | u32 => change (BitCodec.encode (α := BitVec 32) x).length ≤ 512 * (1 + 1); simp
  | u64 => change (BitCodec.encode (α := BitVec 64) x).length ≤ 512 * (1 + 1); simp
  | bv128 => change (BitCodec.encode (α := BitVec 128) x).length ≤ 512 * (1 + 1); simp
  | bv256 => change (BitCodec.encode (α := BitVec 256) x).length ≤ 512 * (1 + 1); simp
  | bv512 => change (BitCodec.encode (α := BitVec 512) x).length ≤ 512 * (2 + 1); simp
  | fin n =>
    change (BitCodec.encode (α := ℕ) x.val).length ≤ 512 * (max 1 (bits x.val) + 1)
    have := encode_nat_length_le x.val
    have : bits x.val ≤ max 1 (bits x.val) := le_max_right _ _
    omega
  | pk =>
    change (BitCodec.encode (α := List.Vector (BitVec 8) 32) x.bytes).length ≤ 512 * (2 + 1)
    rw [encode_vector_const_length 8 (fun b => by simp)]; omega
  | idKey =>
    change (BitCodec.encode (α := List.Vector (BitVec 8) 32) x.publicKey.bytes).length ≤
      512 * (2 + 1)
    rw [encode_vector_const_length 8 (fun b => by simp)]; omega
  | plain =>
    change (BitCodec.encode (α := List.Vector (BitVec 8) ℓ) x).length ≤ 512 * (ℓ / 32 + 1 + 1)
    rw [encode_vector_const_length 8 (fun b => by simp)]
    omega
  | pt => exact hs.elim
  | ghostSt => exact hs.elim
  | binSt => exact hs.elim

/-- `pt` is linear in blocks (`sz = 1`) whenever its codec has length `≤ KPt`. -/
theorem atomicSortLenLe_pt (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (KPt : ℕ)
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ KPt) :
    SortLenLe (S := atomicSig ℓ Pt) KPt .pt := by
  intro x
  have := hPt x
  change (BitCodec.encode x).length ≤ KPt * (1 + 1)
  omega

/-- **Words moved by an `atomicSig` op call.** For a list-free, table-free type whose sorts are
fixed-width (`pbytes w` / `bytes w` with `w ≤ W`), or `pt` with a codec of length `≤ KPt`, a value
fitting the block bound `B` encodes in at most `tyNodes t * (9 * W + KPt + 514) * (B + 1)` bits. -/
theorem atomic_encode_length_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (KPt W B : ℕ)
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ KPt) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl)
    (hf : tyFlat t)
    (hs : tyAllBase (fun (s : AtomicSort) => (atomicFixedWidth s ∨ s = AtomicSort.pt) ∧
      ∀ w : ℕ+, (s = AtomicSort.pbytes w ∨ s = AtomicSort.bytes w) →
      (w : ℕ) ≤ W) t)
    (x : t.denote) (hx : t.Fits B x) :
    (@BitCodec.encode _ (t.bitCodec h) x).length ≤ tyNodes t * ((9 * W + KPt + 514) * (B + 1)) := by
  have hK : tyAllBase (SortLenLe (S := atomicSig ℓ Pt) (9 * W + KPt + 512)) t := by
    refine tyAllBase_mono (fun s hs' => ?_) t hs
    rcases hs' with ⟨hfw | rfl, hw⟩
    · refine (atomicSortLenLe ℓ Pt s hfw).mono ?_
      cases s with
      | pbytes w => have := hw w (Or.inl rfl); simp only [atomicK]; omega
      | bytes w => have := hw w (Or.inr rfl); simp only [atomicK]; omega
      | _ => simp only [atomicK]; omega
    · exact (atomicSortLenLe_pt ℓ Pt KPt hPt).mono (K' := 9 * W + KPt + 512) (by omega)
  have := Ty.encode_length_le (9 * W + KPt + 512) B t h hf hK x hx
  have e : 9 * W + KPt + 512 + 2 = 9 * W + KPt + 514 := by omega
  rw [e] at this
  exact this

/-! ### Variable-length sorts: `binSt` (quadratic in blocks) -/

theorem encodeList_length_le {α : Type} [BitCodec α] (c : ℕ)
    (hc : ∀ x : α, (BitCodec.encode x).length ≤ c) :
    ∀ l : List α, (BitCodec.encode l).length ≤ l.length * (c + 1) + 1
  | [] => by change ([false] : List Bool).length ≤ _; simp
  | x :: xs => by
      have h := encodeList_length_le c hc xs
      have hx := hc x
      change (true :: (BitCodec.encode x ++ encodeList xs)).length ≤ _
      change (encodeList xs).length ≤ _ at h
      rw [List.length_cons, List.length_append, List.length_cons]
      nlinarith

/-- Like `encodeList_length_le`, with the element bound only on members. -/
theorem encodeList_length_le_mem {α : Type} [BitCodec α] (c : ℕ) :
    ∀ l : List α, (∀ x ∈ l, (BitCodec.encode x).length ≤ c) →
      (BitCodec.encode l).length ≤ l.length * (c + 1) + 1
  | [], _ => by change ([false] : List Bool).length ≤ _; simp
  | x :: xs, hc => by
      have h := encodeList_length_le_mem c xs (fun y hy => hc y (List.mem_cons_of_mem _ hy))
      have hx := hc x List.mem_cons_self
      change (true :: (BitCodec.encode x ++ encodeList xs)).length ≤ _
      change (encodeList xs).length ≤ _ at h
      rw [List.length_cons, List.length_append, List.length_cons]
      nlinarith

theorem foldr_max_ge_init {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (i : ℕ), i ≤ l.foldr (fun p acc => max acc (f p)) i
  | [], _ => le_rfl
  | _ :: xs, i => (foldr_max_ge_init f xs i).trans (le_max_left _ _)

theorem foldr_max_ge_mem {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (i : ℕ) (x : α), x ∈ l → f x ≤ l.foldr (fun p acc => max acc (f p)) i
  | [], _, _, h => absurd h List.not_mem_nil
  | y :: xs, i, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact le_max_right _ _
      · exact (foldr_max_ge_mem f xs i x h).trans (le_max_left _ _)

/-- **`binSt` is quadratic in blocks**: `len ≤ 300 * (B + 1) ^ 2` when `binStBlocks ≤ B`. Its
`epochs.chains` list may hold up to `B` entries, each with a `B`-bit epoch, so no linear bound
in `binStBlocks` holds. -/
theorem binSt_encode_length_le (bs : BinState) (B : ℕ) (hB : ReductionDsl.binStBlocks bs ≤ B) :
    (BitCodec.encode bs).length ≤ 300 * (B + 1) ^ 2 := by
  unfold ReductionDsl.binStBlocks at hB
  simp only [max_le_iff] at hB
  obtain ⟨-, hbytes, hch, hep⟩ := hB
  have hlen : bs.epochs.chains.length ≤ B :=
    (foldr_max_ge_init _ _ _).trans hch
  have hmem : ∀ p ∈ bs.epochs.chains, bits p.2 ≤ B := fun p hp =>
    (foldr_max_ge_mem (fun p : PublicKey × ℕ => bits p.2) _ _ p hp).trans hch
  have hpk : ∀ k : PublicKey, (BitCodec.encode k).length = 256 := fun k => by
    change (BitCodec.encode (α := List.Vector (BitVec 8) 32) k.bytes).length = 256
    rw [encode_vector_const_length 8 (fun b => by simp)]
  have hchains : (BitCodec.encode bs.epochs.chains).length ≤ B * (2 * B + 259) + 1 := by
    have h := encodeList_length_le_mem (2 * B + 258) bs.epochs.chains (fun p hp => by
      change (BitCodec.encode p.1 ++ BitCodec.encode p.2).length ≤ _
      rw [List.length_append, hpk]
      have := encode_nat_length_le p.2
      have := hmem p hp
      omega)
    calc _ ≤ bs.epochs.chains.length * (2 * B + 258 + 1) + 1 := h
      _ ≤ B * (2 * B + 259) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul hlen (by omega)) 1
  have hby : (BitCodec.encode bs.bytes).length = bs.bytes.length * 9 + 1 :=
    encodeList_const_length (α := BitVec 8) 8 (fun b => by simp) bs.bytes
  have hbl : bs.bytes.length ≤ 32 * B + 31 := by omega
  have hepl := encode_nat_length_le bs.epochs.epoch
  change (BitCodec.encode bs.party ++ (BitCodec.encode bs.bytes ++
    (BitCodec.encode bs.epochs.epoch ++ BitCodec.encode bs.epochs.chains))).length ≤ _
  have hparty : (BitCodec.encode bs.party).length = 1 := by
    change (BitCodec.encode (α := Bool) _).length = 1; rfl
  simp only [List.length_append, hparty, hby]
  nlinarith

end Computational.Proofs.WordRAM.DslBitCodecProofs
