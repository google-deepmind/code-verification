/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import BugInjection.Proofs.Computational.Tier1a.MutantAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.BugV5Bug25ComputeMacDecomp
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Protocol.Placement

/-!
# ProofLib V5 Proof for `Natural/Bug25` `SignalMessage::compute_mac`

Proves `bug25_compute_mac_ok` over the canonical mutant `CodeAtom`
`bug25ComputeMacAtom` (`MutantAtoms`), which hashes `&message[1..]`
instead of `message` (omitting the version byte from the HMAC input) whenever
`1 ≤ msg.length`. Takes only minimal individual callee `AbiCallOk`s (zero
`ProtocolPlacementCore` or bundled `Protocol*Ctx` dependencies).
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMac

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CodeAtomLoaded Dfrac Entails SepPersistent SepProp
  bupd_mono ptsTo ptsToU64 ptsToU8 ptsToUninit ptsTo_append
  ptsTo_uninit_of_full pure_sepConj_elim_left sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (
  freePhysRefund mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.HMAC (
  ShaState chunks64 hmacSha256Trunc8 keyToBytes32 sha256IV toBEBytes
)
open CryptoGames.LibsignalSession (
  IdentityKey PublicKey ShaCompress computeMac
)
open LibsignalBinary.Generated.Protocol (
  rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCsaH01afIOROt_18libsignal_protocolAtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_365AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_243AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_366AtomId
)
open LibsignalBinary.Proofs.Protocol.Placement (sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt PublicKeyAt resultOkNeg2Word
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  sha256CompressBlocksCallSpec shaStateBytes
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec publicKeySerializeSym
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  HmacSha256At HmacSha256Own bitlen_orr_eq chunks64_append_of_dvd
  chunks64_exact_one eor63_of_lt64 hmacFinalize_eq_hmacWith hmacIpadBlock
  hmacIpadBlock_length hmacKeyPadded_length hmacNewFromSliceSpec hmacOpadBlock
  hmacOpadBlock_length hmacSha256Bytes hmacSha256Bytes_length hmacWith_length
  leBytes64_rev64_eq_toBEBytes_8 ptsTo_demote_eq ptsTo_merge_at
  sha256FinalizeState sha256With_length shaStateBytes_length
  shaStateBytes_rev32_pair_eq simdRev32_128 toBEBytes_8_length
)
open scoped LibsignalBinary.Proofs.Protocol.CryptoHmacInit
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (
  computeMacPhysAfter computeMacSlotsAfter
)
open BugInjection.Proofs.Computational.Tier1a.MutantAtoms (
  bug25ComputeMacAtom bug25ComputeMac_ro_2500Id
)
open GeneratedLean.VDec.BugV5Bug25ComputeMacDecomp (
  bug25ComputeMac_cc bug25ComputeMac_ccTable bug25ComputeMac_hints
  bug25ComputeMac_l2 bug25ComputeMac_lowerSoundWith
)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
  ProofLib.Core.V5 ProofLib.Arm64.V5

attribute [local simp]
  shaStateBytes_length sha256With_length hmacWith_length hmacKeyPadded_length
  hmacIpadBlock_length hmacOpadBlock_length toBEBytes_8_length

/-! ## 1. Parameterized `computeMacSpecOf` & `Bug25` Spec -/

/-- Parameterized `AbiSpec` for `SignalMessage::compute_mac` with custom MAC
function `macFn` and precondition `msgPre`. -/
@[expose] def computeMacSpecOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (macFn : IdentityKey → IdentityKey → BitVec 256 → List (BitVec 8) →
      List (BitVec 8))
    (msgPre : List (BitVec 8) → Prop)
    (m : MallocngIface onExit pl)
    (sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr : BitVec 64)
    (dqS dqR dqKey dqMsg : Dfrac)
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256)
    (msg : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 496 + Nat.max 4640 (Nat.max (32 + m.mallocStackNeed)
    m.freeStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = senderIkPtr ∧ rb.x2 = receiverIkPtr ∧
      rb.x3 = macKeyPtr ∧ rb.x4 = 32#64 ∧
      rb.x5 = msgPtr ∧ rb.x6 = BitVec.ofNat 64 msg.length ∧
      sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ macKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧
      msgPtr.toNat + msg.length ≤ 2 ^ 64 ∧ msg.length < 2 ^ 58 ∧
      msgPre msg ∧
      2 * mallocPhysCost 33 ≤ physAvail ∧ 2 * mallocSlotsCost 33 ≤
        slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    IdentityKeyAt senderIkPtr dqS senderIk ∗
    IdentityKeyAt receiverIkPtr dqR receiverIk ∗
    ptsTo macKeyPtr dqKey (keyToBytes32 macKey) ∗
    ptsTo msgPtr dqMsg msg ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    IdentityKeyAt senderIkPtr dqS senderIk ∗
    IdentityKeyAt receiverIkPtr dqR receiverIk ∗
    ptsTo macKeyPtr dqKey (keyToBytes32 macKey) ∗
    ptsTo msgPtr dqMsg msg ∗
    ptsToU64 sretPtr .full resultOkNeg2Word ∗
    ptsTo (sretPtr + 8#64) .full (macFn senderIk receiverIk macKey msg) ∗
    ptsToUninit (sretPtr + 16#64) 32 ∗
    m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail)

#derive_abi_frames computeMacSpecOf

/-- `Bug25` MAC evaluator: drops the leading version byte (`msg.drop 1`). -/
@[expose] def bug25ComputeMacFn (F : ShaCompress)
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256)
    (msg : List (BitVec 8)) : List (BitVec 8) :=
  computeMac F senderIk receiverIk macKey (msg.drop 1)

/-! ## 2. Pure & Separation-Logic Byte Helpers -/

private abbrev hmacNewAtomId :=
  rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCsaH01afIOROt_18libsignal_protocolAtomId

private theorem ptsTo_cons_eq (p : BitVec 64) (dq : Dfrac) (b : BitVec 8)
    (bs : List (BitVec 8)) (hbd : (b :: bs).length ≤ 2 ^ 64) :
    ptsTo p dq (b :: bs) = (ptsToU8 p dq b ∗ ptsTo (p + 1#64) dq bs) := by
  rw [show (b :: bs) = [b] ++ bs from rfl, ptsTo_append (by simp at hbd ⊢; omega)]; rfl

private theorem ab_off_facts {a : BitVec 64} (h16 : a.toNat % 16 = 0) (hb : a.toNat + 400 ≤ 2 ^ 64)
    (off sz : Nat) (hsz : off + sz ≤ 400) (hpos : 0 < sz := by omega) :
    (a + BitVec.ofNat 64 off).toNat = a.toNat + off ∧
      (a + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 ∧
      (off % 4 = 0 → (a + BitVec.ofNat 64 off).toNat % 4 = 0) := by
  have hadd : (a + BitVec.ofNat 64 off).toNat = a.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  exact ⟨hadd, by omega, fun h4 => by rw [hadd]; omega⟩

private theorem cm_ab0_mod16 {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout bug25ComputeMac_hints.frameSize bug25ComputeMac_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  obtain ⟨sp0, h16, rfl⟩ := hab
  change (sp0 + intToBv64 (-496)).toNat % 16 = 0
  have h496 : (intToBv64 (-496)).toNat = 2 ^ 64 - 496 := by decide +kernel
  rw [BitVec.toNat_add, h496]
  have hlt : sp0.toNat < 2 ^ 64 := sp0.isLt
  omega

private theorem arm64RawSimdEval_1408 (x : BitVec 128) :
    arm64RawSimdEval 1408 [.v128 x] = some [.v128 (simdRev32_128 x)] := by
  have hkey : (1408 : RawId) = (SimdRawKey.twoRegMisc true true 0#2 0#5).toRawId := by decide +kernel
  rw [hkey]
  have hiff := arm64RawSimdRel_twoRegMisc_iff (q := true) (u := true) (size := 0#2) (opcode := 0#5)
    (by decide +kernel) x [.v128 (simdRev32_128 x)] (by decide +kernel)
  have hrel := arm64RawSimdRel_iff_eval (SimdRawKey.twoRegMisc true true 0#2 0#5).toRawId
    [.v128 x] [.v128 (simdRev32_128 x)] (by decide +kernel)
  rw [← hrel, hiff]
  refine ⟨simdRev32_128 x, ?_, rfl⟩
  unfold evalSimdTwoRegMiscVal
  simp only [show (!true && (0#5 : BitVec 5) == 0#5 && (0#2 : BitVec 2) != 3#2) = false by decide +kernel,
    show (true && (0#5 : BitVec 5) == 0#5 && decide ((0#2 : BitVec 2).toNat < 2)) = true by decide +kernel,
    Bool.false_eq_true, ↓reduceIte,
    show 8 <<< (0#2 : BitVec 2).toNat = 8 by decide +kernel,
    show BitVec.truncate 32 ((1#64 : BitVec 64) <<< 8 - 1#64) = 0xff#32 by decide +kernel]
  apply congrArg some
  norm_rev32
  simp only [show (32 / 8 - 1) * 8 = 24 by decide +kernel,
    show (32 / 8 - 1 - 1) * 8 = 16 by decide +kernel,
    show (32 / 8 - 1 - 2) * 8 = 8 by decide +kernel]
  rfl

private theorem wpOps_isaRaw_1408 {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {argVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {Pre : SepProp} {x : BitVec 128}
    (hArg : envGetList env [argVar] = [.v128 x])
    (hCont : Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      rest (.v128 (simdRev32_128 x) :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (.isaRaw 1408 [argVar] :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hArg (arm64RawSimdEval_1408 x) hCont

private theorem merge_take16_4 (base : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 64) :
    (ptsTo base .full (List.take 16 (List.drop 0 bs)) ∗
      ptsTo (base + 16#64) .full (List.take 16 (List.drop 16 bs)) ∗
      ptsTo (base + 32#64) .full (List.take 16 (List.drop 32 bs)) ∗
      ptsTo (base + 48#64) .full (List.take 16 (List.drop 48 bs))) =
    ptsTo base .full bs := by
  repeat (rw [← sepConj_assoc])
  rw [ptsTo_merge_at base .full _ _ 16 (by simp [h]) (by simp [h]),
      ptsTo_merge_at base .full _ _ 32 (by simp [h]) (by simp [h]),
      ptsTo_merge_at base .full _ _ 48 (by simp [h]) (by simp [h])]
  apply congrArg (ptsTo base .full)
  have hstep : ∀ k, k + 16 ≤ 64 → List.take 16 (List.drop k bs) ++ List.drop (k + 16) bs = List.drop k bs := fun k _ => by
    rw [show List.drop (k + 16) bs = List.drop 16 (List.drop k bs) by simp [List.drop_drop],
        List.take_append_drop]
  have h64 : List.drop 64 bs = [] := List.drop_eq_nil_of_le (by omega)
  simp only [List.append_assoc]
  rw [show List.take 16 (List.drop 48 bs) = List.take 16 (List.drop 48 bs) ++ List.drop 64 bs by rw [h64, List.append_nil],
      hstep 48 (by omega), hstep 32 (by omega), hstep 16 (by omega), hstep 0 (by omega), List.drop_zero]

private theorem ptsTo_split4_16 (base : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 64) :
    ptsTo base .full bs =
      (ptsTo base .full (List.take 16 (List.drop 0 bs)) ∗
        ptsTo (base + 16#64) .full (List.take 16 (List.drop 16 bs)) ∗
        ptsTo (base + 32#64) .full (List.take 16 (List.drop 32 bs)) ∗
        ptsTo (base + 48#64) .full (List.take 16 (List.drop 48 bs))) :=
  (merge_take16_4 base bs h).symm

private theorem merge_take16_9 (base : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 144) :
    (ptsTo base .full (List.take 16 (List.drop 0 bs)) ∗
      ptsTo (base + 16#64) .full (List.take 16 (List.drop 16 bs)) ∗
      ptsTo (base + 32#64) .full (List.take 16 (List.drop 32 bs)) ∗
      ptsTo (base + 48#64) .full (List.take 16 (List.drop 48 bs)) ∗
      ptsTo (base + 64#64) .full (List.take 16 (List.drop 64 bs)) ∗
      ptsTo (base + 80#64) .full (List.take 16 (List.drop 80 bs)) ∗
      ptsTo (base + 96#64) .full (List.take 16 (List.drop 96 bs)) ∗
      ptsTo (base + 112#64) .full (List.take 16 (List.drop 112 bs)) ∗
      ptsTo (base + 128#64) .full (List.take 16 (List.drop 128 bs))) =
    ptsTo base .full bs := by
  repeat (rw [← sepConj_assoc])
  rw [ptsTo_merge_at base .full _ _ 16 (by simp [h]) (by simp [h]),
      ptsTo_merge_at base .full _ _ 32 (by simp [h]) (by simp [h]),
      ptsTo_merge_at base .full _ _ 48 (by simp [h]) (by simp [h]),
      ptsTo_merge_at base .full _ _ 64 (by simp [h]) (by simp [h]),
      ptsTo_merge_at base .full _ _ 80 (by simp [h]) (by simp [h]),
      ptsTo_merge_at base .full _ _ 96 (by simp [h]) (by simp [h]),
      ptsTo_merge_at base .full _ _ 112 (by simp [h]) (by simp [h]),
      ptsTo_merge_at base .full _ _ 128 (by simp [h]) (by simp [h])]
  apply congrArg (ptsTo base .full)
  have hstep : ∀ k, k + 16 ≤ 144 → List.take 16 (List.drop k bs) ++ List.drop (k + 16) bs = List.drop k bs := fun k _ => by
    rw [show List.drop (k + 16) bs = List.drop 16 (List.drop k bs) by simp [List.drop_drop],
        List.take_append_drop]
  have h144 : List.drop 144 bs = [] := List.drop_eq_nil_of_le (by omega)
  simp only [List.append_assoc]
  rw [show List.take 16 (List.drop 128 bs) = List.take 16 (List.drop 128 bs) ++ List.drop 144 bs by rw [h144, List.append_nil],
      hstep 128 (by omega), hstep 112 (by omega), hstep 96 (by omega), hstep 80 (by omega),
      hstep 64 (by omega), hstep 48 (by omega), hstep 32 (by omega), hstep 16 (by omega),
      hstep 0 (by omega), List.drop_zero]

private theorem split_hmacSha256Bytes_at (F : ShaCompress) (base : BitVec 64)
    (key data pad : List (BitVec 8)) (hpad : pad.length = 63 - data.length % 64) :
    let pos := data.length % 64
    let nblk := data.length / 64
    let rem := data.drop (64 * nblk)
    let inner0 := (chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key))
    let opadSt := F sha256IV (hmacOpadBlock F key)
    ptsTo base .full (hmacSha256Bytes F key data pad) =
      (ptsTo base .full rem ∗
        ptsTo (base + BitVec.ofNat 64 pos) .full (pad ++ [BitVec.ofNat 8 pos]) ∗
        ptsTo (base + 64#64) .full (shaStateBytes inner0) ∗
        ptsToU64 (base + 96#64) .full (BitVec.ofNat 64 (1 + nblk)) ∗
        ptsTo (base + 104#64) .full (shaStateBytes opadSt) ∗
        ptsToU64 (base + 136#64) .full 1#64) := by
  dsimp only; unfold hmacSha256Bytes ptsToU64
  set pos := data.length % 64
  set nblk := data.length / 64
  have hpos64 : pos < 64 := Nat.mod_lt _ (by decide +kernel)
  have hremLen : (data.drop (64 * nblk)).length = pos := by simp [pos, nblk]; omega
  simp only [List.append_assoc]
  conv_lhs =>
    rw [ptsTo_append (bs1 := data.drop (64 * nblk)) (by simp [hremLen, hpad, AtomSep.Pure.leBytes64_length]; omega), hremLen,
        ← List.append_assoc pad [BitVec.ofNat 8 pos],
        ptsTo_append (bs1 := pad ++ [BitVec.ofNat 8 pos]) (by simp [hpad, AtomSep.Pure.leBytes64_length]; omega),
        show (pad ++ [BitVec.ofNat 8 pos]).length = 64 - pos by simp [hpad]; omega,
        BitVec.add_assoc base, ← BitVec.ofNat_add, show pos + (64 - pos) = 64 by omega,
        ptsTo_append (bs1 := shaStateBytes _) (by simp [AtomSep.Pure.leBytes64_length]), shaStateBytes_length,
        show base + 64#64 + 32#64 = base + 96#64 by bv_omega,
        ptsTo_append (bs1 := leBytes64 _) (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length,
        show base + 96#64 + 8#64 = base + 104#64 by bv_omega,
        ptsTo_append (bs1 := shaStateBytes _) (by simp [AtomSep.Pure.leBytes64_length]), shaStateBytes_length,
        show base + 104#64 + 32#64 = base + 136#64 by bv_omega]

private theorem sep_drop_pure {φ : Prop} {P Q : SepProp} (h : P ⊢ Q) : (⌜φ⌝ ∗ P) ⊢ Q :=
  Entails.trans (AtomSep.sepConj_elim_right ⌜φ⌝ P) h

private theorem boxSliceRegsOwn_33 {block : BitVec 64 → Nat → SepProp}
    {ptr len : BitVec 64} {bs : List (BitVec 8)} (hbs : bs.length = 33) :
    BoxSliceRegsOwn block ptr len bs =
      (⌜33 < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat + 33 ≤ 2 ^ 64 ∧ len = 33#64⌝ ∗
        ptsTo ptr .full bs ∗ block ptr 33) := by
  unfold BoxSliceRegsOwn; rw [hbs]; simp

private theorem evalAdd_decodeLE_leBytes64 (sa : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tb : BitVec 64) (a b : BitVec 64) :
    Val.encodeLE MemW.w64 (evalCorePureOp sa ab tb (.bin .add .w64)
      [Val.decodeLE MemW.w64 (List.take MemW.w64.bytes (List.drop 0 (leBytes64 a))), Val.int W.w64 b]) =
      leBytes64 (a + b) := by
  change leBytes64 (word64OfBytesLE (List.take 8 (leBytes64 a)) 0 + b) = _
  rw [List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length]),
      AtomSep.Pure.word64OfBytesLE_leBytes64]

private theorem lhs_bupd_store {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {A B F : SepProp}
    (hAB : A ⊢ |==> B)
    (hCont : (B ∗ F) ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (.store w addrVar valVar :: rest) env k) :
    (A ∗ F) ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (.store w addrVar valVar :: rest) env k :=
  Entails.trans (AtomSep.sepConj_mono_left F hAB)
    (Entails.trans (AtomSep.bupd_frame_r B F)
      (Entails.trans (bupd_mono hCont)
        (instElimBupdWpOpsStore (progArch arm64V4Arch .erased P ext cfg onExit)
          ext cfg ab onExit w addrVar valVar rest env k).elim_bupd))

private theorem lhs_bupd_call {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {A B F : SepProp}
    (hAB : A ⊢ |==> B)
    (hCont : (B ∗ F) ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (.call sym cc argVars :: rest) env k) :
    (A ∗ F) ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (.call sym cc argVars :: rest) env k :=
  Entails.trans (AtomSep.sepConj_mono_left F hAB)
    (Entails.trans (AtomSep.bupd_frame_r B F)
      (Entails.trans (bupd_mono hCont)
        (ProofLib.Core.V5.instElimBupdWpOpsProgCall arm64V4Arch P ext cfg ab onExit sym cc argVars rest env k).elim_bupd))

private theorem merge_hmac144_at (base : BitVec 64)
    (b0 : List (BitVec 8)) (posByte : BitVec 8) (stIn : ShaState) (nblkW : BitVec 64) (stOp : ShaState)
    (hb0 : b0.length = 63) :
    (ptsTo base .full b0 ∗ ptsTo (base + 63#64) .full [posByte] ∗
      ptsTo (base + 64#64) .full (shaStateBytes stIn) ∗ ptsToU64 (base + 96#64) .full nblkW ∗
      ptsTo (base + 104#64) .full (shaStateBytes stOp) ∗ ptsToU64 (base + 136#64) .full 1#64) =
    ptsTo base .full (b0 ++ [posByte] ++ shaStateBytes stIn ++ leBytes64 nblkW ++
      shaStateBytes stOp ++ leBytes64 1#64) := by
  unfold ptsToU64
  repeat (rw [← sepConj_assoc])
  rw [ptsTo_merge_at base .full _ _ 63 hb0 (by simp),
      ptsTo_merge_at base .full _ _ 64 (by simp [hb0]) (by simp),
      ptsTo_merge_at base .full _ _ 96 (by simp [hb0]) (by simp [AtomSep.Pure.leBytes64_length]),
      ptsTo_merge_at base .full _ _ 104 (by simp [hb0, AtomSep.Pure.leBytes64_length]) (by simp),
      ptsTo_merge_at base .full _ _ 136 (by simp [hb0, AtomSep.Pure.leBytes64_length])
        (by simp [AtomSep.Pure.leBytes64_length])]

private theorem hmacSha256Bytes_byte63 (F : ShaCompress) (key data pad : List (BitVec 8))
    (hpad : pad.length = 63 - data.length % 64) :
    let bs := hmacSha256Bytes F key data pad
    (List.take 16 (List.drop 48 bs))[15]'(by
      have := hmacSha256Bytes_length F key data pad hpad; simp [bs, this]) =
      BitVec.ofNat 8 (data.length % 64) := by
  dsimp only
  set pos := data.length % 64
  set nblk := data.length / 64
  have hpos64 : pos < 64 := Nat.mod_lt _ (by decide +kernel)
  have hremLen : (data.drop (64 * nblk)).length = pos := by simp [pos, nblk]; omega
  have h63 : (data.drop (64 * nblk) ++ pad).length = 63 := by simp [hremLen, hpad]; omega
  have h144 : (hmacSha256Bytes F key data pad).length = 144 := hmacSha256Bytes_length F key data pad hpad
  have hget : (List.take 16 (List.drop 48 (hmacSha256Bytes F key data pad)))[15]'(by simp [h144]) =
      (hmacSha256Bytes F key data pad)[63]'(by omega) := by
    simp [List.getElem_take, List.getElem_drop]
  rw [hget]
  have heq : hmacSha256Bytes F key data pad =
      ((data.drop (64 * nblk) ++ pad) ++ [BitVec.ofNat 8 pos]) ++
      (shaStateBytes ((chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key))) ++
        leBytes64 (BitVec.ofNat 64 (1 + nblk)) ++ shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64) := by
    unfold hmacSha256Bytes; simp [List.append_assoc, nblk, pos]
  simp_rw [heq]
  rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, h63]; omega),
      List.getElem_append_right (by omega)]
  simp only [h63, Nat.sub_self, List.getElem_singleton]

private theorem hmacSha256Bytes_u64_96 (F : ShaCompress) (key data pad : List (BitVec 8))
    (hpad : pad.length = 63 - data.length % 64) :
    Val.decodeLE .w64 (List.take 8 (List.drop 0 (List.take 16 (List.drop 96 (hmacSha256Bytes F key data pad))))) =
      .int .w64 (BitVec.ofNat 64 (1 + data.length / 64)) := by
  set pos := data.length % 64
  set nblk := data.length / 64
  have hpos64 : pos < 64 := Nat.mod_lt _ (by decide +kernel)
  have hremLen : (data.drop (64 * nblk)).length = pos := by simp [pos, nblk]; omega
  have h96 : (data.drop (64 * nblk) ++ pad ++ [BitVec.ofNat 8 pos] ++
      shaStateBytes ((chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key)))).length = 96 := by
    simp [hremLen, hpad]; omega
  have hdrop96 : List.drop 96 (hmacSha256Bytes F key data pad) =
      leBytes64 (BitVec.ofNat 64 (1 + nblk)) ++ shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64 := by
    unfold hmacSha256Bytes
    set pfx := data.drop (64 * nblk) ++ pad ++ [BitVec.ofNat 8 pos] ++
      shaStateBytes ((chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key)))
    change List.drop 96 (pfx ++ leBytes64 (BitVec.ofNat 64 (1 + nblk)) ++
      shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64) = _
    rw [List.append_assoc pfx, List.append_assoc pfx,
        List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
  rw [hdrop96, List.drop_zero, List.take_take, Nat.min_eq_left (by decide +kernel : 8 ≤ 16),
      List.append_assoc, List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length]),
      List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])]
  rw [show leBytes64 (BitVec.ofNat 64 (1 + nblk)) = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (1 + nblk))) from rfl,
      Val.decodeLE_encodeLE .w64 rfl]

private theorem demote_pad1_at (base : BitVec 64) (pad : List (BitVec 8)) (pos : Nat)
    (hpos64 : pos < 64) (hpad : pad.length = 63 - pos) (hnw : base.toNat + 64 ≤ 2 ^ 64) :
    ptsTo (base + BitVec.ofNat 64 pos) .full (pad ++ [BitVec.ofNat 8 pos]) ⊢
      |==> (ptsToUninit (base + BitVec.ofNat 64 pos) 1 ∗
        ptsToUninit (base + BitVec.ofNat 64 (pos + 1)) (63 - pos)) := by
  refine Entails.trans (ptsTo_uninit_of_full _ _) (bupd_mono (Entails.of_eq ?_))
  have hpos : (base + BitVec.ofNat 64 pos).toNat = base.toNat + pos := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  rw [List.length_append, hpad, List.length_singleton, show (63 - pos) + 1 = 1 + (63 - pos) by omega,
      ← AtomSep.atomAddr_add_off_add base pos 1, ← AtomSep.ptsToUninit_merge_step (by omega)]

private theorem merge_rem_pad80_at (base aPos aPos1 : BitVec 64) (rem : List (BitVec 8)) (pos : Nat)
    (haPos : aPos = base + BitVec.ofNat 64 pos) (haPos1 : aPos1 = base + BitVec.ofNat 64 (pos + 1))
    (hrem : rem.length = pos) (hpos : pos < 64) :
    (ptsTo base .full rem ∗ ptsTo aPos .full [0x80#8] ∗
      ptsTo aPos1 .full (List.replicate (63 - pos) 0#8)) =
    ptsTo base .full (rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8) := by
  rw [haPos, haPos1, List.append_assoc, ptsTo_append (by simp [hrem]; omega), hrem,
      ptsTo_append (by simp; omega), List.length_singleton, AtomSep.atomAddr_add_off_add base pos 1]

private theorem decodeLE_w128_take16 (bs : List (BitVec 8)) (k : Nat) (hk : k + 16 ≤ bs.length) :
    Val.decodeLE MemW.w128 (List.take 16 (List.drop k bs)) =
      .v128 (word128OfBytesLE bs k) := by
  change Val.v128 (word128OfBytesLE (List.take 16 (List.drop k bs)) 0) = _
  apply congrArg Val.v128
  rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE _ 0),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by simp; omega),
      ← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE bs k),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      List.take_take, Nat.min_self]

private theorem bvBswap_w64_eq_rev64 (w : BitVec 64) : bvBswap .w64 w = rev64 w := by
  unfold bvBswap rev64; bv_solve

private theorem outerSt_u32_trunc8 (outerSt : ShaState) :
    let w0 := word32OfBytesLE (List.take 4 (List.drop 0 (shaStateBytes outerSt))) 0
    let w1 := word32OfBytesLE (List.take 4 (List.drop 4 (shaStateBytes outerSt))) 0
    leBytes64 (rev64 (w1.zeroExtend 64 ||| (w0.zeroExtend 64 <<< 32))) =
      (outerSt.toList.flatMap (toBEBytes 4)).take 8 := by
  rcases outerSt with ⟨l, hl⟩
  rcases l with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hl)
  dsimp only
  simp only [shaStateBytes, List.Vector.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  set rest := leBytes32 u2 ++ (leBytes32 u3 ++ (leBytes32 u4 ++ (leBytes32 u5 ++ (leBytes32 u6 ++ leBytes32 u7))))
  have h0 : List.take 4 (List.drop 0 (leBytes32 u0 ++ (leBytes32 u1 ++ rest))) = leBytes32 u0 := by
    rw [List.drop_zero, List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes32_length]),
        List.take_of_length_le (by simp [AtomSep.Pure.leBytes32_length])]
  have h4 : List.take 4 (List.drop 4 (leBytes32 u0 ++ (leBytes32 u1 ++ rest))) = leBytes32 u1 := by
    rw [List.drop_append_of_le_length (by simp [AtomSep.Pure.leBytes32_length]),
        List.drop_eq_nil_of_le (by simp [AtomSep.Pure.leBytes32_length]), List.nil_append,
        List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes32_length]),
        List.take_of_length_le (by simp [AtomSep.Pure.leBytes32_length])]
  rw [h0, h4, AtomSep.Pure.word32OfBytesLE_leBytes32, AtomSep.Pure.word32OfBytesLE_leBytes32,
      leBytes64_rev64_eq_toBEBytes_8]
  simp only [toBEBytes]
  repeat (apply congrArg₂ List.cons (by bv_solve))
  rfl

private theorem ids66_msg_drop {ids66 msg : List (BitVec 8)} (hids66 : ids66.length = 66) (q : Nat) :
    (ids66 ++ msg).drop (64 * (2 + q)) = (msg.drop 62).drop (64 * q) := by
  rw [show 64 * (2 + q) = 66 + (62 + 64 * q) by omega,
      List.drop_append, List.drop_of_length_le (l := ids66) (by omega), List.nil_append,
      hids66, show 66 + (62 + 64 * q) - 66 = 62 + 64 * q by omega, ← List.drop_drop]

private theorem ids66_msg_chunks64_take {ids66 msg : List (BitVec 8)}
    (hids66 : ids66.length = 66) (hge62 : 62 ≤ msg.length) (q : Nat) :
    chunks64 ((ids66 ++ msg).take (64 * (2 + q))) =
      [ids66.take 64, ids66.drop 64 ++ msg.take 62] ++ chunks64 ((msg.drop 62).take (64 * q)) := by
  set blk1 := ids66.drop 64 ++ msg.take 62
  have hblk1_64 : blk1.length = 64 := by simp [blk1, hids66, List.length_take_of_le hge62]
  have ht : (ids66 ++ msg).take (64 * (2 + q)) =
      ids66.take 64 ++ blk1 ++ (msg.drop 62).take (64 * q) := by
    rw [show 64 * (2 + q) = 66 + (62 + 64 * q) by omega,
        List.take_append, List.take_of_length_le (l := ids66) (by omega), hids66,
        show 66 + (62 + 64 * q) - 66 = 62 + 64 * q by omega]
    conv_lhs => enter [2]; rw [← List.take_append_drop 62 msg,
      List.take_append,
      List.take_of_length_le (l := msg.take 62) (by rw [List.length_take_of_le hge62]; omega),
      List.length_take_of_le hge62, show 62 + 64 * q - 62 = 64 * q by omega]
    conv_lhs => enter [1]; rw [← List.take_append_drop 64 ids66]
    simp only [blk1, List.append_assoc]
  rw [ht, List.append_assoc (ids66.take 64),
      chunks64_append_of_dvd (ids66.take 64) _ (by simp [hids66]),
      chunks64_exact_one (ids66.take 64) (by simp [hids66]),
      chunks64_append_of_dvd blk1 _ (by rw [hblk1_64]),
      chunks64_exact_one blk1 hblk1_64]
  simp only [List.nil_append, List.cons_append]

private theorem hmacSha256Bytes_lt62 (F : ShaCompress) (key ids66 msg pad61 : List (BitVec 8))
    (hids66 : ids66.length = 66) (hlt62 : msg.length < 62) :
    ids66.drop 64 ++ msg ++ pad61.drop msg.length ++ [BitVec.ofNat 8 (2 + msg.length)] ++
      shaStateBytes ((chunks64 (ids66.take 64)).foldl F (F sha256IV (hmacIpadBlock F key))) ++
      leBytes64 2#64 ++ shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64 =
    hmacSha256Bytes F key (ids66 ++ msg) (pad61.drop msg.length) := by
  have htot_div : (ids66 ++ msg).length / 64 = 1 := by simp [hids66]; omega
  have htot_mod : (ids66 ++ msg).length % 64 = 2 + msg.length := by simp [hids66]; omega
  unfold hmacSha256Bytes; simp only [htot_div, htot_mod]
  rw [show 64 * 1 = 64 from rfl, show BitVec.ofNat 64 (1 + 1) = 2#64 from rfl,
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]

private theorem hmacSha256Bytes_ge62 (F : ShaCompress) (key ids66 msg padRem : List (BitVec 8))
    (hids66 : ids66.length = 66) (hge62 : 62 ≤ msg.length) :
    let tail := msg.drop 62; let q := tail.length / 64; let r := tail.length % 64
    let blk1 := ids66.drop 64 ++ msg.take 62
    tail.drop (64 * q) ++ padRem ++ [BitVec.ofNat 8 r] ++
      shaStateBytes ((chunks64 (tail.take (64 * q))).foldl F
        (F ((chunks64 (ids66.take 64)).foldl F (F sha256IV (hmacIpadBlock F key))) blk1)) ++
      leBytes64 (3#64 + BitVec.ofNat 64 q) ++
      shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64 =
    hmacSha256Bytes F key (ids66 ++ msg) padRem := by
  dsimp only; set tail := msg.drop 62; set q := tail.length / 64; set r := tail.length % 64
  have htailLen : tail.length = msg.length - 62 := List.length_drop
  have htot_div : (ids66 ++ msg).length / 64 = 2 + q := by simp [hids66, q, htailLen]; omega
  have htot_mod : (ids66 ++ msg).length % 64 = r := by simp [hids66, r, htailLen]; omega
  have h3q : (3#64 + BitVec.ofNat 64 q) = BitVec.ofNat 64 (1 + (2 + q)) := by
    rw [show 1 + (2 + q) = 3 + q by omega, BitVec.ofNat_add]
  unfold hmacSha256Bytes; simp only [htot_div, htot_mod]
  rw [ids66_msg_drop hids66 q, ids66_msg_chunks64_take hids66 hge62 q, h3q,
      chunks64_exact_one (ids66.take 64) (by simp [hids66])]; rfl

/-! ## 3. ProofLib V5 `MidProg`, `Arm64EnvCtx`, & Linking -/

private def cmSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 100 => pl.atomAddr bug25ComputeMacAtom.id
  | 0 => pl.atomAddr hmacNewAtomId
  | 1 => pl.symAddr publicKeySerializeSym
  | 2 => pl.symAddr "memcpy"
  | 3 => pl.symAddr sha256CompressSym
  | 4 => pl.symAddr rustDeallocSym
  | 5 => pl.symAddr "memset"
  | 6 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_365AtomId
  | 7 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_243AtomId
  | 8 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_366AtomId
  | 9 => pl.symAddr "_RNvNtCs2kXltWtc1W_4core6result13unwrap_failed"
  | 10 => pl.atomAddr bug25ComputeMac_ro_2500Id
  | 11 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice5index16slice_index_fail"
  | _ => 0#64

private def cmMaxCalleeStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed)

private def cmStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 100 => 496 + cmMaxCalleeStack m
  | 0 => 4640
  | 1 => 32 + m.mallocStackNeed
  | 2 => 0
  | 3 => 4096
  | 4 => m.freeStackNeed
  | 5 => 0
  | _ => 0

private def cmHmacPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) (outPtr keyPtr : BitVec 64)
    (dqKey : Dfrac) (key : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [x0, x1, x2] =>
    ⌜x0 = outPtr ∧ x1 = keyPtr ∧ x2 = BitVec.ofNat 64 key.length ∧ outPtr.toNat % 4 = 0 ∧
      outPtr.toNat + 152 ≤ 2 ^ 64 ∧ keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ key.length < 2 ^ 60⌝ ∗
    ptsToUninit outPtr 152 ∗ ptsTo keyPtr dqKey key ∗ m.Heap pa sa
  | _ => ⌜False⌝

private def cmHmacPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (pa sa : Nat) (outPtr keyPtr : BitVec 64)
    (dqKey : Dfrac) (key : List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, _ =>
    ptsToU64 outPtr .full 0#64 ∗ HmacSha256Own F (outPtr + 8#64) key [] ∗
    ptsTo keyPtr dqKey key ∗ m.Heap pa sa

private def cmPkSerPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey)
    (pa sa : Nat) : List (BitVec 64) → SepProp
  | [x0] =>
    ⌜x0 = pkPtr ∧ mallocPhysCost 33 ≤ pa ∧ mallocSlotsCost 33 ≤ sa⌝ ∗
    PublicKeyAt pkPtr dqPk pk ∗ m.Heap pa sa
  | _ => ⌜False⌝

private def cmPkSerPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey)
    (pa sa : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0, r1] =>
    PublicKeyAt pkPtr dqPk pk ∗ BoxSliceRegsOwn m.Block r0 r1 pk.serialize ∗
    m.Heap (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33)
  | _, _ => ⌜False⌝

private def cmMemcpyPre (dq : Dfrac) (srcBs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src, n] =>
    ⌜srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs
  | _ => ⌜False⌝

private def cmMemcpyPost (dq : Dfrac) (srcBs : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], [r0] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r0 = dst⌝
  | _, _ => ⌜False⌝

private def cmSha256Pre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac)
    (st : ShaState) (n : Nat) (bs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [x0, x1, x2] =>
    ⌜x0 = stPtr ∧ x1 = blkPtr ∧ x2 = BitVec.ofNat 64 n ∧
      1 ≤ n ∧ n < 2 ^ 58 ∧ bs.length = 64 * n ∧
      stPtr.toNat % 4 = 0 ∧ stPtr.toNat + 32 ≤ 2 ^ 64 ∧ blkPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    m.Heap pa sa ∗ ptsTo stPtr .full (shaStateBytes st) ∗ ptsTo blkPtr dqBlk bs
  | _ => ⌜False⌝

private def cmSha256Post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (pa sa : Nat) (stPtr blkPtr : BitVec 64)
    (dqBlk : Dfrac) (st : ShaState) (bs : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, _ =>
    m.Heap pa sa ∗ ptsTo stPtr .full (shaStateBytes ((chunks64 bs).foldl F st)) ∗
    ptsTo blkPtr dqBlk bs

private def cmDeallocPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (pa sa : Nat) : List (BitVec 64) → SepProp
  | [x0, _, _] =>
    ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr 33 ∗ m.Block ptr 33 ∗ m.Heap pa sa
  | _ => ⌜False⌝

private def cmDeallocPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, _ => m.Heap (pa + freePhysRefund 33) sa

private def cmMemsetPre : List (BitVec 64) → SepProp
  | [dst, _, n] => ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat
  | _ => ⌜False⌝

private def cmMemsetPost : List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, c, n], [r0] =>
    ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ ⌜r0 = dst⌝
  | _, _ => ⌜False⌝

private def cmBaseEnv (pl : LinkPlacement) : Arm64EnvCtx :=
  { symAddr := cmSymAddr pl
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False
    callConvs := bug25ComputeMac_ccTable }

private def cmExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) : Arm64EnvCtx :=
  (cmBaseEnv pl)
    |>.withCallFam 0 1 (fun (p : Nat × Nat × BitVec 64 × BitVec 64 × Dfrac × List (BitVec 8)) =>
      mkV4GprSpec 1 3 0 (cmHmacPre m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
        (cmHmacPost F m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2))
    |>.withCallFam 1 2 (fun (p : BitVec 64 × Dfrac × PublicKey × Nat × Nat) =>
      mkV4GprSpec 2 1 2 (cmPkSerPre m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
        (cmPkSerPost m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    |>.withCallFam 2 3 (fun (p : Dfrac × List (BitVec 8)) =>
      mkV4GprSpec 3 3 1 (cmMemcpyPre p.1 p.2) (cmMemcpyPost p.1 p.2))
    |>.withCallFam 3 3 (fun (p : Nat × Nat × BitVec 64 × BitVec 64 × Dfrac × ShaState × Nat × List (BitVec 8)) =>
      mkV4GprSpec 3 3 1 (cmSha256Pre m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
        (cmSha256Post F m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.2))
    |>.withCallFam 4 1 (fun (p : BitVec 64 × Nat × Nat) =>
      mkV4GprSpec 1 3 0 (cmDeallocPre m p.1 p.2.1 p.2.2) (cmDeallocPost m p.2.1 p.2.2))
    |>.withCall 5 3 (mkV4GprSpec 3 3 1 cmMemsetPre cmMemsetPost)

private theorem cmExt_hmac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (pa sa : Nat) (outPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8)) :
    (cmExt F m).calls 0 1 (mkV4GprSpec 1 3 0
      (cmHmacPre m pa sa outPtr keyPtr dqKey key)
      (cmHmacPost F m pa sa outPtr keyPtr dqKey key)) :=
  Arm64EnvCtx.withCall_prev <| Arm64EnvCtx.withCallFam_prev <| Arm64EnvCtx.withCallFam_prev <|
    Arm64EnvCtx.withCallFam_prev <| Arm64EnvCtx.withCallFam_prev <|
      Arm64EnvCtx.withCallFam_self _ _ _ _ (pa, sa, outPtr, keyPtr, dqKey, key)

private theorem cmExt_pkSer {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey) (pa sa : Nat) :
    (cmExt F m).calls 1 2 (mkV4GprSpec 2 1 2
      (cmPkSerPre m pkPtr dqPk pk pa sa) (cmPkSerPost m pkPtr dqPk pk pa sa)) :=
  Arm64EnvCtx.withCall_prev <| Arm64EnvCtx.withCallFam_prev <| Arm64EnvCtx.withCallFam_prev <|
    Arm64EnvCtx.withCallFam_prev <|
      Arm64EnvCtx.withCallFam_self _ _ _ _ (pkPtr, dqPk, pk, pa, sa)

private theorem cmExt_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    (cmExt F m).calls 2 3 (mkV4GprSpec 3 3 1 (cmMemcpyPre dq srcBs) (cmMemcpyPost dq srcBs)) :=
  Arm64EnvCtx.withCall_prev <| Arm64EnvCtx.withCallFam_prev <| Arm64EnvCtx.withCallFam_prev <|
    Arm64EnvCtx.withCallFam_self _ _ _ _ (dq, srcBs)

private theorem cmExt_sha256 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (pa sa : Nat) (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac)
    (st : ShaState) (n : Nat) (bs : List (BitVec 8)) :
    (cmExt F m).calls 3 3 (mkV4GprSpec 3 3 1
      (cmSha256Pre m pa sa stPtr blkPtr dqBlk st n bs)
      (cmSha256Post F m pa sa stPtr blkPtr dqBlk st bs)) :=
  Arm64EnvCtx.withCall_prev <| Arm64EnvCtx.withCallFam_prev <|
    Arm64EnvCtx.withCallFam_self _ _ _ _ (pa, sa, stPtr, blkPtr, dqBlk, st, n, bs)

private theorem cmExt_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (ptr : BitVec 64) (pa sa : Nat) :
    (cmExt F m).calls 4 1 (mkV4GprSpec 1 3 0 (cmDeallocPre m ptr pa sa) (cmDeallocPost m pa sa)) :=
  Arm64EnvCtx.withCall_prev <| Arm64EnvCtx.withCallFam_self _ _ _ _ (ptr, pa, sa)

private theorem cmExt_memset {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) :
    (cmExt F m).calls 5 3 (mkV4GprSpec 3 3 1 cmMemsetPre cmMemsetPost) :=
  Arm64EnvCtx.withCall_self _ _ _ _

private def cmFn : MidFn :=
  { cc := 0
    fn := bug25ComputeMac_l2
    abPred := FrameChunksAbLayout bug25ComputeMac_hints.frameSize bug25ComputeMac_hints.chunks }

private def cmProg : MidProg :=
  MidProg.empty.add 100 cmFn

private theorem cm_ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (hdealloc33 : ∀ ptr pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr 33 pa sa m.freeStackNeed))
    (hpkSer : ∀ pkPtr dqPk pk pa sa,
      AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
        (publicKeySerializeSpec m pkPtr dqPk pk pa sa))
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hhmacInit : ∀ pa sa outPtr keyPtr dqKey key,
      AbiCallOk onExit (pl.atomAddr hmacNewAtomId) ctx
        (hmacNewFromSliceSpec F (m.Heap pa sa) outPtr keyPtr dqKey key)) :
    Arm64ExtSound onExit ctx (cmExt F m) (cmStackOf m) .sysv := by
  have hBase : Arm64ExtSound onExit ctx (cmBaseEnv pl) (cmStackOf m) .sysv :=
    fun _ _ _ _ _ h => False.elim h
  have h0 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 0) (ccId := 1) (nArgs := 3) (nRets := 0)
    (abiSpec := fun (p : Nat × Nat × BitVec 64 × BitVec 64 × Dfrac × List (BitVec 8)) =>
      hmacNewFromSliceSpec F (m.Heap p.1 p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (preFn := fun p => cmHmacPre m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (postFn := fun p => cmHmacPost F m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    hBase rfl (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (fun p => hhmacInit p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
  have h1 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 1) (ccId := 2) (nArgs := 1) (nRets := 2)
    (abiSpec := fun (p : BitVec 64 × Dfrac × PublicKey × Nat × Nat) =>
      publicKeySerializeSpec m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (preFn := fun p => cmPkSerPre m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (postFn := fun p => cmPkSerPost m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    h0 rfl (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (fun p => hpkSer p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 2) (ccId := 3) (nArgs := 3) (nRets := 1)
    (abiSpec := fun (p : Dfrac × List (BitVec 8)) => memcpyUninitSpec p.1 p.2)
    (preFn := fun p => cmMemcpyPre p.1 p.2)
    (postFn := fun p => cmMemcpyPost p.1 p.2)
    h1 rfl (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (fun p => hmemcpy p.1 p.2)
  have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 3) (ccId := 3) (nArgs := 3) (nRets := 1)
    (abiSpec := fun (p : Nat × Nat × BitVec 64 × BitVec 64 × Dfrac × ShaState × Nat × List (BitVec 8)) =>
      sha256CompressBlocksCallSpec F 4096 (m.Heap p.1 p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
        p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
    (preFn := fun p => cmSha256Pre m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
    (postFn := fun p => cmSha256Post F m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
    h2 rfl (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (fun p => hsha256 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
  have h4 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 4) (ccId := 1) (nArgs := 3) (nRets := 0)
    (abiSpec := fun (p : BitVec 64 × Nat × Nat) =>
      freeBlockBudgetSpec m.Heap m.Block p.1 33 p.2.1 p.2.2 m.freeStackNeed)
    (preFn := fun p => cmDeallocPre m p.1 p.2.1 p.2.2)
    (postFn := fun p => cmDeallocPost m p.2.1 p.2.2)
    h3 rfl (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (fun p => hdealloc33 p.1 p.2.1 p.2.2)
  exact arm64ExtSound_withCall_abiCallOk_gpr (sym := 5) (ccId := 3) (nArgs := 3) (nRets := 1)
    (abiSpec := memsetUninitSpec) (preFn := cmMemsetPre) (postFn := cmMemsetPost)
    h4 rfl (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hmemset

private theorem cm_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (hcode : ctx ⊢ CodeAtomLoaded bug25ComputeMacAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug25ComputeMacAtom.id off = none)
    (hdealloc33 : ∀ ptr pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr 33 pa sa m.freeStackNeed))
    (hpkSer : ∀ pkPtr dqPk pk pa sa,
      AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
        (publicKeySerializeSpec m pkPtr dqPk pk pa sa))
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hhmacInit : ∀ pa sa outPtr keyPtr dqKey key,
      AbiCallOk onExit (pl.atomAddr hmacNewAtomId) ctx
        (hmacNewFromSliceSpec F (m.Heap pa sa) outPtr keyPtr dqKey key)) :
    Arm64ProgLinked onExit ctx cmProg (cmExt F m) (cmStackOf m) .sysv := by
  refine (arm64ProgLinked_empty
    (cm_ext_sound F m hdealloc33 hpkSer hsha256 hmemcpy hmemset hhmacInit)).add
    (cc := bug25ComputeMac_cc) rfl (fun envCtx hSym _ _ hEnv => ?_)
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded bug25ComputeMacAtom pl :=
    Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers hnoVen)
  refine bug25ComputeMac_lowerSoundWith onExit pl ctx envCtx (cmMaxCalleeStack m)
    (fun d => cmStackOf m d.sym) hcode hVen ?_ ?_ ?_
  · intro d hd
    simp only [bug25ComputeMac_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [cmStackOf, cmMaxCalleeStack]
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    · exact Nat.zero_le _
    · exact Nat.le_trans (by decide +kernel : 4096 ≤ 4640) (Nat.le_max_left _ _)
    · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [bug25ComputeMac_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨rfl, ?_⟩ <;>
      exact (by simpa only [LinkPlacement.resolveTarget_atom_zero, LinkPlacement.resolveTarget_sym_zero,
        cmExt, cmBaseEnv, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.withCallFam_symAddr, cmSymAddr,
        hmacNewAtomId, publicKeySerializeSym, sha256CompressSym, rustDeallocSym]
        using hEnv _ _ _ _ _ hLk hSig hCall)
  · intro d hd
    simp only [bug25ComputeMac_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [hSym] <;>
      simp only [cmExt, cmBaseEnv, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.withCallFam_symAddr,
        cmSymAddr, LinkPlacement.resolveTarget_atom_zero]

/-! ## 4. Finalize Tail (`b29..b32`) -/

set_option maxHeartbeats 400000 in
private theorem cm_finalize_b31 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64)
    (sretPtr : BitVec 64) (key data bs blkIn : List (BitVec 8))
    (innerCur : ShaState) (pa sa : Nat) (R H200 H288 : SepProp)
    (hab16 : (ab 0).toNat % 16 = 0) (habBnd : (ab 0).toNat + 400 ≤ 2 ^ 64)
    (hdataLt : data.length < 2 ^ 59) (hbs144 : bs.length = 144) (hblkIn56 : blkIn.length = 56)
    (h200 : H200 ⊢ |==> ptsToUninit (ab 0 + 200#64) 8)
    (h288 : H288 ⊢ |==> ptsToUninit (ab 0 + 288#64) 112)
    (hfinEq : F innerCur (blkIn ++ toBEBytes 8 (BitVec.ofNat 64 ((1 + data.length / 64) * 512 + (data.length % 64) * 8))) =
      sha256FinalizeState F (64 + data.length) (data.drop (64 * (data.length / 64)))
        ((chunks64 (data.take (64 * (data.length / 64)))).foldl F (F sha256IV (hmacIpadBlock F key)))) :
    (R ∗ ptsToUninit sretPtr 48 ∗ ptsTo (ab 0) .full bs ∗
      ptsTo (ab 0 + 144#64) .full blkIn ∗ H200 ∗
      ptsTo (ab 0 + 208#64) .full (shaStateBytes innerCur) ∗
      ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 (1 + data.length / 64)) ∗
      ptsTo (ab 0 + 248#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F key))) ∗
      ptsToU64 (ab 0 + 280#64) .full 1#64 ∗
      H288 ∗ m.Heap pa sa) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased cmProg (cmExt F m) { tlsBase := tp } (fun o _ => onExit o))
      .erased (cmExt F m) { tlsBase := tp } bug25ComputeMac_l2 ab
      (fun rv => |==> (midAllocaRes arm64V4Arch.logic bug25ComputeMac_l2.allocas ab ∗
        matchGprList 1 rv (fun _ => R ∗
          ptsToU64 sretPtr .full resultOkNeg2Word ∗
          ptsTo (sretPtr + 8#64) .full (hmacSha256Trunc8 F key data) ∗
          ptsToUninit (sretPtr + 16#64) 32 ∗ m.Heap pa sa)))
      (fun _ => ⌜False⌝) (fun o _ => onExit o)
      31 [.int .w64 sretPtr, .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 144#64),
          .int .w64 128#64, .int .w64 (BitVec.ofNat 64 (data.length % 64)),
          .int .w64 (BitVec.ofNat 64 (1 + data.length / 64)), .int .w64 (ab 0 + 144#64)] := by
  set pos := data.length % 64
  set nblk := data.length / 64
  set rem := data.drop (64 * nblk)
  set inner0 := (chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key))
  set opadSt := F sha256IV (hmacOpadBlock F key)
  set innerSt := sha256FinalizeState F (64 + data.length) rem inner0
  set outerHi := [0x80#8] ++ List.replicate 23 0#8 ++ toBEBytes 8 768#64
  set outerBlk := innerSt.toList.flatMap (toBEBytes 4) ++ outerHi
  set blkFull := blkIn ++ toBEBytes 8 (BitVec.ofNat 64 ((1 + nblk) * 512 + pos * 8))
  have hpos64 : pos < 64 := Nat.mod_lt _ (by decide +kernel)
  have hblkFull64 : blkFull.length = 64 := by simp [blkFull, hblkIn56]
  have houterHi32 : outerHi.length = 32 := by decide +kernel
  have houter64 : outerBlk.length = 64 := by
    have hi32 : (innerSt.toList.flatMap (toBEBytes 4)).length = 32 := by
      rw [← shaStateBytes_rev32_pair_eq]; simp [AtomSep.Pure.leBytes128_length]
    simp [outerBlk, hi32, houterHi32]
  have h208_f := ab_off_facts hab16 habBnd 208 32 (by omega)
  have h248_f := ab_off_facts hab16 habBnd 248 32 (by omega)
  have h304_f := ab_off_facts hab16 habBnd 304 64 (by omega)
  have hbitlen : ((BitVec.ofNat 64 (1 + nblk) <<< 9) ||| (BitVec.ofNat 64 pos <<< 3)) =
      BitVec.ofNat 64 ((1 + nblk) * 512 + pos * 8) := by
    rw [show (1 + nblk) * 512 + pos * 8 = 8 * (64 * (1 + nblk) + pos) by omega]
    exact bitlen_orr_eq (nblk := 1 + nblk) (pos := pos) hpos64 (by omega)
  prog_enter
  prog_steps_block
  rw [show ab 0 + 160#64 = (ab 0 + 144#64) + 16#64 by bv_omega]
  prog_steps_block
  refine Entails.trans (by sep_perm) (lhs_bupd_store
    (Entails.trans (AtomSep.sepConj_mono h200 h288) (AtomSep.bupd_sepConj _ _)) ?_)
  prog_alloca_split (ab 0 + 288#64) into [16, 16, 16, 16, 16, 32]
  rw [show ab 0 + 288#64 + 16#64 = ab 0 + 304#64 by bv_omega,
      show ab 0 + 288#64 + 32#64 = ab 0 + 320#64 by bv_omega,
      show ab 0 + 288#64 + 48#64 = ab 0 + 336#64 by bv_omega,
      show ab 0 + 288#64 + 64#64 = ab 0 + 352#64 by bv_omega,
      show ab 0 + 288#64 + 80#64 = ab 0 + 368#64 by bv_omega]
  prog_steps_block
  rw [hbitlen, bvBswap_w64_eq_rev64,
      show Val.encodeLE MemW.w64 (Val.int W.w64 (rev64 (BitVec.ofNat 64 ((1 + nblk) * 512 + pos * 8)))) =
        toBEBytes 8 (BitVec.ofNat 64 ((1 + nblk) * 512 + pos * 8)) by
        change leBytes64 (rev64 _) = _; rw [leBytes64_rev64_eq_toBEBytes_8]]
  have hm_blkFull : (ptsTo (ab 0 + 144#64) .full blkIn ∗
      ptsTo (ab 0 + 200#64) .full (toBEBytes 8 (BitVec.ofNat 64 ((1 + nblk) * 512 + pos * 8)))) =
      ptsTo (ab 0 + 144#64) .full blkFull := by
    rw [show ab 0 + 200#64 = ab 0 + 144#64 + 56#64 by bv_omega,
        ptsTo_merge_at (ab 0 + 144#64) .full _ _ 56 hblkIn56 (by simp)]
  refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hm_blkFull)) ?_)
  rw [show ab 0 + 176#64 = (ab 0 + 144#64) + 32#64 by bv_omega]
  prog_steps_block
  simp only [MemW.bytes]
  have hIn0 : List.take 16 (List.drop 0 blkIn) = List.take 16 (List.drop 0 blkFull) := by
    simp only [blkFull, List.drop_zero, List.take_append_of_le_length (by omega : 16 ≤ blkIn.length)]
  have hIn16 : List.take 16 (List.drop 16 blkIn) = List.take 16 (List.drop 16 blkFull) := by
    simp only [blkFull, List.drop_append_of_le_length (by omega : 16 ≤ blkIn.length),
      List.take_append_of_le_length (by simp [hblkIn56] : 16 ≤ (blkIn.drop 16).length)]
  rw [Val.encodeLE_decodeLE .w128 (by simp [hblkFull64, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [hblkFull64, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [hblkIn56, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [hblkIn56, MemW.bytes]),
      hIn0, hIn16]
  have hmerge304 := merge_take16_4 (ab 0 + 304#64) blkFull hblkFull64
  refine Entails.trans (by
    rw [show ab 0 + 320#64 = ab 0 + 304#64 + 16#64 by bv_omega,
        show ab 0 + 336#64 = ab 0 + 304#64 + 32#64 by bv_omega,
        show ab 0 + 352#64 = ab 0 + 304#64 + 48#64 by bv_omega]
    sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hmerge304)) ?_)
  prog_ext_call! (cmExt_sha256 F m pa sa (ab 0 + 208#64) (ab 0 + 304#64) .full innerCur 1 blkFull) => _r_c1
  · exact ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, by simpa using hblkFull64,
      h208_f.2.2 (by decide +kernel), h208_f.2.1, by rw [hblkFull64]; exact h304_f.2.1⟩
  rw [chunks64_exact_one blkFull hblkFull64, List.foldl_cons, List.foldl_nil, hfinEq]
  have hinner32 : (shaStateBytes innerSt).length = 32 := shaStateBytes_length _
  prog_steps_block
  rw [show ab 0 + 224#64 = (ab 0 + 208#64) + 16#64 by bv_omega]
  prog_steps_block
  refine Entails.trans (by sep_perm) (lhs_bupd_store (ptsTo_demote_eq (ab 0 + 144#64) blkFull hblkFull64) ?_)
  prog_alloca_split (ab 0 + 144#64) into [16, 16, 1, 8, 8, 7, 8]
  rw [show ab 0 + 144#64 + 16#64 = ab 0 + 160#64 by bv_omega,
      show ab 0 + 144#64 + 32#64 = ab 0 + 176#64 by bv_omega,
      show ab 0 + 144#64 + 33#64 = ab 0 + 177#64 by bv_omega,
      show ab 0 + 144#64 + 41#64 = ab 0 + 185#64 by bv_omega,
      show ab 0 + 144#64 + 49#64 = ab 0 + 193#64 by bv_omega,
      show ab 0 + 144#64 + 56#64 = ab 0 + 200#64 by bv_omega]
  prog_steps_block
  simp only [MemW.bytes]
  rw [decodeLE_w128_take16 (shaStateBytes innerSt) 0 (by omega),
      decodeLE_w128_take16 (shaStateBytes innerSt) 16 (by omega)]
  refine wpOps_isaRaw_1408 rfl ?_
  refine wpOps_isaRaw_1408 rfl ?_
  prog_steps_block
  have h0_split : ptsTo (ab 0 + 185#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 0#64)) =
      (ptsTo (ab 0 + 185#64) .full (List.replicate 7 0#8) ∗ ptsTo (ab 0 + 192#64) .full [0#8]) := by
    rw [show Val.encodeLE MemW.w64 (Val.int W.w64 0#64) = List.replicate 7 0#8 ++ [0#8] by decide +kernel,
        ptsTo_append (by decide +kernel), List.length_replicate,
        show ab 0 + 185#64 + 7#64 = ab 0 + 192#64 by bv_omega]
  have h192_uninit : (ptsTo (ab 0 + 192#64) .full [0#8] ∗ ptsToUninit (ab 0 + 193#64) 7) ⊢
      |==> ptsToUninit (ab 0 + 192#64) 8 := by
    refine Entails.trans (AtomSep.sepConj_mono_left _ (ptsTo_demote_eq (ab 0 + 192#64) [0#8] rfl))
      (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono (Entails.of_eq ?_)))
    have h192 : (ab 0 + 192#64).toNat + 8 ≤ 2 ^ 64 := (ab_off_facts hab16 habBnd 192 8 (by omega)).2.1
    rw [show ab 0 + 193#64 = ab 0 + 192#64 + 1#64 by bv_omega, List.length_singleton]
    exact AtomSep.ptsToUninit_merge_step (by omega) (base := ab 0 + 192#64) (m := 1) (n := 7)
  rw [h0_split]
  refine Entails.trans (by sep_perm) (lhs_bupd_store h192_uninit ?_)
  prog_steps_block
  have hlo144 : (ptsTo (ab 0 + 144#64) .full (Val.encodeLE MemW.w128 (Val.v128 (simdRev32_128 (word128OfBytesLE (shaStateBytes innerSt) 0)))) ∗
      ptsTo (ab 0 + 160#64) .full (Val.encodeLE MemW.w128 (Val.v128 (simdRev32_128 (word128OfBytesLE (shaStateBytes innerSt) 16))))) =
      ptsTo (ab 0 + 144#64) .full (innerSt.toList.flatMap (toBEBytes 4)) := by
    change (ptsTo (ab 0 + 144#64) .full (leBytes128 _) ∗ ptsTo (ab 0 + 160#64) .full (leBytes128 _)) = _
    rw [show ab 0 + 160#64 = ab 0 + 144#64 + 16#64 by bv_omega,
        ptsTo_merge_at (ab 0 + 144#64) .full _ _ 16 (AtomSep.Pure.leBytes128_length _)
          (by simp [AtomSep.Pure.leBytes128_length])]
    apply congrArg (ptsTo (ab 0 + 144#64) .full); exact shaStateBytes_rev32_pair_eq innerSt
  have hhi176 : (ptsTo (ab 0 + 176#64) .full [128#8] ∗
      ptsTo (ab 0 + 177#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 0#64)) ∗
      ptsTo (ab 0 + 185#64) .full (List.replicate 7 0#8) ∗
      ptsTo (ab 0 + 192#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 0#64)) ∗
      ptsTo (ab 0 + 200#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (bvBswap W.w64 768#64)))) =
      ptsTo (ab 0 + 176#64) .full outerHi := by
    rw [bvBswap_w64_eq_rev64,
        show Val.encodeLE MemW.w64 (Val.int W.w64 (rev64 768#64)) = toBEBytes 8 768#64 by
          change leBytes64 (rev64 _) = _; rw [leBytes64_rev64_eq_toBEBytes_8],
        show Val.encodeLE MemW.w64 (Val.int W.w64 0#64) = List.replicate 8 0#8 by decide +kernel,
        show ab 0 + 177#64 = ab 0 + 176#64 + 1#64 by bv_omega,
        show ab 0 + 185#64 = ab 0 + 176#64 + 9#64 by bv_omega,
        show ab 0 + 192#64 = ab 0 + 176#64 + 16#64 by bv_omega,
        show ab 0 + 200#64 = ab 0 + 176#64 + 24#64 by bv_omega]
    simp only [← sepConj_assoc]
    rw [ptsTo_merge_at (ab 0 + 176#64) .full _ _ 1 rfl (by decide +kernel),
        ptsTo_merge_at (ab 0 + 176#64) .full _ _ 9 (by decide +kernel) (by decide +kernel),
        ptsTo_merge_at (ab 0 + 176#64) .full _ _ 16 (by decide +kernel) (by decide +kernel),
        ptsTo_merge_at (ab 0 + 176#64) .full _ _ 24 (by decide +kernel) (by decide +kernel)]
    rfl
  have houter144 : (ptsTo (ab 0 + 144#64) .full (innerSt.toList.flatMap (toBEBytes 4)) ∗
      ptsTo (ab 0 + 176#64) .full outerHi) = ptsTo (ab 0 + 144#64) .full outerBlk := by
    have h32lo : (innerSt.toList.flatMap (toBEBytes 4)).length = 32 := by
      rw [← shaStateBytes_rev32_pair_eq]; simp [AtomSep.Pure.leBytes128_length]
    rw [show ab 0 + 176#64 = ab 0 + 144#64 + 32#64 by bv_omega,
        ptsTo_merge_at (ab 0 + 144#64) .full _ _ 32 h32lo (by rw [houterHi32]; omega)]
  rw [show (256#64 : BitVec 64) ||| (1#64 <<< 9) = 768#64 by decide +kernel]
  refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hlo144)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hhi176)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq houter144)) ?_)
  have hsplit304 :
      ptsTo (ab 0 + 304#64) .full
          (List.take 0 blkFull ++ leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes innerSt) 0)) ++
            List.drop (0 + 16) blkFull) =
      (ptsTo (ab 0 + 304#64) .full (Val.encodeLE MemW.w128 (Val.v128 (simdRev32_128 (word128OfBytesLE (shaStateBytes innerSt) 0)))) ∗
       ptsTo (ab 0 + 320#64) .full (List.take 16 (List.drop 16 blkFull)) ∗
       ptsTo (ab 0 + 336#64) .full (List.take 16 (List.drop 32 blkFull)) ∗
       ptsTo (ab 0 + 352#64) .full (List.take 16 (List.drop 48 blkFull))) := by
    have hlen1 : (List.take 0 blkFull ++ leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes innerSt) 0)) ++
        List.drop (0 + 16) blkFull).length = 64 := by
      simp [hblkFull64, AtomSep.Pure.leBytes128_length]
    rw [ptsTo_split4_16 (ab 0 + 304#64) _ hlen1,
        show ab 0 + 304#64 + 16#64 = ab 0 + 320#64 by bv_omega,
        show ab 0 + 304#64 + 32#64 = ab 0 + 336#64 by bv_omega,
        show ab 0 + 304#64 + 48#64 = ab 0 + 352#64 by bv_omega]
    have h16 : (leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes innerSt) 0))).length = 16 :=
      AtomSep.Pure.leBytes128_length _
    set v0 := leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes innerSt) 0))
    have hd0 : List.take 16 (List.drop 0 (List.take 0 blkFull ++ v0 ++ List.drop (0 + 16) blkFull)) =
        Val.encodeLE MemW.w128 (Val.v128 (simdRev32_128 (word128OfBytesLE (shaStateBytes innerSt) 0))) := by
      simp [List.take_left' h16]; rfl
    have hd16 : List.drop 16 (List.take 0 blkFull ++ v0 ++ List.drop (0 + 16) blkFull) = List.drop 16 blkFull := by
      simp [List.drop_left' h16]
    have hd32 : List.drop 32 (List.take 0 blkFull ++ v0 ++ List.drop (0 + 16) blkFull) = List.drop 32 blkFull := by
      rw [show (32 : Nat) = 16 + 16 from rfl, ← List.drop_drop, hd16, List.drop_drop]
    have hd48 : List.drop 48 (List.take 0 blkFull ++ v0 ++ List.drop (0 + 16) blkFull) = List.drop 48 blkFull := by
      simp only [List.take_zero, List.nil_append, Nat.zero_add]
      rw [List.drop_append, h16, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
    rw [hd0, hd16, hd32, hd48]
  refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hsplit304)) ?_)
  have hbf0 : (List.take 16 (List.drop 0 blkFull)).length = 16 := by simp [hblkFull64]
  have hbf16 : (List.take 16 (List.drop 16 blkFull)).length = 16 := by simp [hblkFull64]
  have hbf32 : (List.take 16 (List.drop 32 blkFull)).length = 16 := by simp [hblkFull64]
  have hbf48 : (List.take 16 (List.drop 48 blkFull)).length = 16 := by simp [hblkFull64]
  prog_steps_block
  rw [show ab 0 + 176#64 = (ab 0 + 144#64) + 32#64 by bv_omega]
  prog_steps_block
  simp only [MemW.bytes]
  rw [Val.encodeLE_decodeLE .w128 (by simp [houter64, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [houter64, MemW.bytes])]
  have hlo304 : (ptsTo (ab 0 + 304#64) .full (Val.encodeLE MemW.w128 (Val.v128 (simdRev32_128 (word128OfBytesLE (shaStateBytes innerSt) 0)))) ∗
      ptsTo (ab 0 + 320#64) .full (Val.encodeLE MemW.w128 (Val.v128 (simdRev32_128 (word128OfBytesLE (shaStateBytes innerSt) 16))))) =
      ptsTo (ab 0 + 304#64) .full (innerSt.toList.flatMap (toBEBytes 4)) := by
    change (ptsTo (ab 0 + 304#64) .full (leBytes128 _) ∗ ptsTo (ab 0 + 320#64) .full (leBytes128 _)) = _
    rw [show ab 0 + 320#64 = ab 0 + 304#64 + 16#64 by bv_omega,
        ptsTo_merge_at (ab 0 + 304#64) .full _ _ 16 (AtomSep.Pure.leBytes128_length _)
          (by simp [AtomSep.Pure.leBytes128_length])]
    apply congrArg (ptsTo (ab 0 + 304#64) .full); exact shaStateBytes_rev32_pair_eq innerSt
  have hhi336 : (ptsTo (ab 0 + 336#64) .full (List.take 16 (List.drop 32 outerBlk)) ∗
      ptsTo (ab 0 + 352#64) .full (List.take 16 (List.drop 48 outerBlk))) =
      ptsTo (ab 0 + 336#64) .full outerHi := by
    have h32lo : (innerSt.toList.flatMap (toBEBytes 4)).length = 32 := by
      rw [← shaStateBytes_rev32_pair_eq]; simp [AtomSep.Pure.leBytes128_length]
    rw [show ab 0 + 352#64 = ab 0 + 336#64 + 16#64 by bv_omega,
        ptsTo_merge_at (ab 0 + 336#64) .full _ _ 16 (by simp [houter64]) (by simp [houter64])]
    apply congrArg (ptsTo (ab 0 + 336#64) .full)
    have hd32 : List.drop 32 outerBlk = outerHi := by
      dsimp only [outerBlk]
      rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
    have hd48 : List.drop 48 outerBlk = List.drop 16 outerHi := by
      rw [show List.drop 48 outerBlk = List.drop 16 (List.drop 32 outerBlk) by simp [List.drop_drop], hd32]
    rw [hd32, hd48, List.take_of_length_le (l := List.drop 16 outerHi) (by simp [houterHi32]),
        List.take_append_drop]
  have houter304 : (ptsTo (ab 0 + 304#64) .full (innerSt.toList.flatMap (toBEBytes 4)) ∗
      ptsTo (ab 0 + 336#64) .full outerHi) = ptsTo (ab 0 + 304#64) .full outerBlk := by
    have h32lo : (innerSt.toList.flatMap (toBEBytes 4)).length = 32 := by
      rw [← shaStateBytes_rev32_pair_eq]; simp [AtomSep.Pure.leBytes128_length]
    rw [show ab 0 + 336#64 = ab 0 + 304#64 + 32#64 by bv_omega,
        ptsTo_merge_at (ab 0 + 304#64) .full _ _ 32 h32lo (by rw [houterHi32]; omega)]
  refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hlo304)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hhi336)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq houter304)) ?_)
  prog_ext_call! (cmExt_sha256 F m pa sa (ab 0 + 248#64) (ab 0 + 304#64) .full opadSt 1 outerBlk) => _r_c2
  · exact ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, by simpa using houter64,
      h248_f.2.2 (by decide +kernel), h248_f.2.1, by rw [houter64]; exact h304_f.2.1⟩
  rw [chunks64_exact_one outerBlk houter64, List.foldl_cons, List.foldl_nil]
  have houterSt32 : (shaStateBytes (F opadSt outerBlk)).length = 32 := shaStateBytes_length _
  prog_steps_block
  refine Entails.trans (by sep_perm) (lhs_bupd_store (ptsTo_demote_eq (ab 0 + 144#64) outerBlk houter64) ?_)
  prog_alloca_split (ab 0 + 144#64) into [16, 16, 16, 15, 1]
  rw [show ab 0 + 144#64 + 16#64 = ab 0 + 160#64 by bv_omega,
      show ab 0 + 144#64 + 32#64 = ab 0 + 176#64 by bv_omega,
      show ab 0 + 144#64 + 48#64 = ab 0 + 192#64 by bv_omega,
      show ab 0 + 144#64 + 63#64 = ab 0 + 207#64 by bv_omega]
  prog_alloca_split sretPtr into [8, 8, 32]
  prog_steps_block
  rw [show ab 0 + 252#64 = (ab 0 + 248#64) + 4#64 by bv_omega]
  prog_steps_block
  have h192_16 : (ptsToUninit (ab 0 + 192#64) 15 ∗
      ptsTo (ab 0 + 207#64) .full [0#8]) ⊢
      |==> ptsToUninit (ab 0 + 192#64) 16 := by
    refine Entails.trans (AtomSep.sepConj_mono_right _
      (ptsTo_demote_eq (ab 0 + 207#64) [0#8] (n := 1) rfl))
      (Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono (Entails.of_eq ?_)))
    rw [show ab 0 + 207#64 = ab 0 + 192#64 + 15#64 by bv_omega]
    exact AtomSep.ptsToUninit_merge_step (by have := (ab_off_facts hab16 habBnd 192 16 (by omega)).2.1; omega)
  have h304_split :
      ptsTo (ab 0 + 304#64) .full (List.take 0 outerBlk ++ leBytes128 0#128 ++ List.drop (0 + 16) outerBlk) =
      (ptsTo (ab 0 + 304#64) .full (Val.encodeLE MemW.w128 (Val.v128 0#128)) ∗
       ptsTo (ab 0 + 320#64) .full (List.drop 16 outerBlk)) := by
    simp only [List.take_zero, List.nil_append, Nat.zero_add]
    rw [ptsTo_append (by simp [houter64, AtomSep.Pure.leBytes128_length]),
        show (leBytes128 0#128).length = 16 by decide +kernel,
        show ab 0 + 304#64 + 16#64 = ab 0 + 320#64 by bv_omega]; rfl
  refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq h304_split)) ?_)
  refine Entails.trans (by sep_perm) (lhs_bupd_store
    (Entails.trans (AtomSep.sepConj_mono (ptsTo_demote_eq (ab 0 + 320#64) (List.drop 16 outerBlk) (n := 48) (by simp [houter64])) h192_16)
      (AtomSep.bupd_sepConj _ _)) ?_)
  prog_alloca_split (ab 0 + 320#64) into [16, 16, 16]
  rw [show ab 0 + 320#64 + 16#64 = ab 0 + 336#64 by bv_omega,
      show ab 0 + 320#64 + 32#64 = ab 0 + 352#64 by bv_omega]
  prog_steps_block
  prog_enter
  prog_steps_block
  -- Reclaim full 400B stack frame `[ab 0 .. ab 0 + 400)` into `midAllocaRes`
  have h400_reclaim :
      (ptsTo (ab 0) .full bs ∗
        ptsTo (ab 0 + 144#64) .full (Val.encodeLE MemW.w128 (Val.decodeLE MemW.w128 (List.take MemW.w128.bytes (List.drop 0 (Val.encodeLE MemW.w128 (Val.v128 0#128)))))) ∗
        ptsTo (ab 0 + 160#64) .full (Val.encodeLE MemW.w128 (Val.decodeLE MemW.w128 (List.take MemW.w128.bytes (List.drop 0 (Val.encodeLE MemW.w128 (Val.v128 0#128)))))) ∗
        ptsTo (ab 0 + 176#64) .full (Val.encodeLE MemW.w128 (Val.decodeLE MemW.w128 (List.take MemW.w128.bytes (List.drop 0 (Val.encodeLE MemW.w128 (Val.v128 0#128)))))) ∗
        ptsTo (ab 0 + 192#64) .full (Val.encodeLE MemW.w128 (Val.decodeLE MemW.w128 (List.take MemW.w128.bytes (List.drop 0 (Val.encodeLE MemW.w128 (Val.v128 0#128)))))) ∗
        ptsTo (ab 0 + 208#64) .full (shaStateBytes innerSt) ∗
        ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 (1 + nblk)) ∗
        ptsTo (ab 0 + 248#64) .full (shaStateBytes (F opadSt outerBlk)) ∗
        ptsToU64 (ab 0 + 280#64) .full 1#64 ∗
        ptsToUninit (ab 0 + 288#64) 16 ∗
        ptsTo (ab 0 + 304#64) .full (Val.encodeLE MemW.w128 (Val.v128 0#128)) ∗
        ptsTo (ab 0 + 320#64) .full (Val.encodeLE MemW.w128 (Val.v128 0#128)) ∗
        ptsTo (ab 0 + 336#64) .full (Val.encodeLE MemW.w128 (Val.v128 0#128)) ∗
        ptsTo (ab 0 + 352#64) .full (Val.encodeLE MemW.w128 (Val.v128 0#128)) ∗
        ptsToUninit (ab 0 + 368#64) 32) ⊢
      |==> midAllocaRes arm64V4Arch.logic bug25ComputeMac_l2.allocas ab := by
    have hstep : ∀ {m n : Nat} {l : List (BitVec 8)},
        l.length = n → m + n ≤ 400 →
        (ptsToUninit (ab 0) m ∗ ptsTo (ab 0 + BitVec.ofNat 64 m) .full l) ⊢
          |==> ptsToUninit (ab 0) (m + n) := by
      intro m n l hl hmn
      refine Entails.trans (AtomSep.sepConj_mono_right _ (ptsTo_demote_eq _ l hl))
        (Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono (Entails.of_eq ?_)))
      exact AtomSep.ptsToUninit_merge_step (by omega)
    have hb_step : ∀ {P Q R : SepProp},
        (P ⊢ |==> Q) → (Q ⊢ |==> R) → (P ⊢ |==> R) := fun h1 h2 =>
      AtomSep.goal_bupd_trans _ _ _ h1 h2
    have hlen16 : (Val.encodeLE MemW.w128 (Val.v128 0#128)).length = 16 := by decide +kernel
    have hlen16' : (Val.encodeLE MemW.w128 (Val.decodeLE MemW.w128
        (List.take MemW.w128.bytes (List.drop 0 (Val.encodeLE MemW.w128 (Val.v128 0#128)))))).length = 16 := by
      decide +kernel
    unfold ptsToU64
    refine hb_step (Entails.trans (AtomSep.sepConj_mono_left _ (ptsTo_demote_eq (ab 0) bs hbs144))
      (AtomSep.bupd_frame_r _ _)) ?_
    refine hb_step (Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _
      (hstep (m := 144) (n := 16) hlen16' (by omega))) (AtomSep.bupd_frame_r _ _))) ?_
    refine hb_step (Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _
      (hstep (m := 160) (n := 16) hlen16' (by omega))) (AtomSep.bupd_frame_r _ _))) ?_
    refine hb_step (Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _
      (hstep (m := 176) (n := 16) hlen16' (by omega))) (AtomSep.bupd_frame_r _ _))) ?_
    refine hb_step (Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _
      (hstep (m := 192) (n := 16) hlen16' (by omega))) (AtomSep.bupd_frame_r _ _))) ?_
    refine hb_step (Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _
      (hstep (m := 208) (n := 32) hinner32 (by omega))) (AtomSep.bupd_frame_r _ _))) ?_
    refine hb_step (Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _
      (hstep (m := 240) (n := 8) (AtomSep.Pure.leBytes64_length (BitVec.ofNat 64 (1 + nblk))) (by omega))) (AtomSep.bupd_frame_r _ _))) ?_
    refine hb_step (Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _
      (hstep (m := 248) (n := 32) houterSt32 (by omega))) (AtomSep.bupd_frame_r _ _))) ?_
    refine hb_step (Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _
      (hstep (m := 280) (n := 8) (AtomSep.Pure.leBytes64_length 1#64) (by omega))) (AtomSep.bupd_frame_r _ _))) ?_
    have hm288 : (ptsToUninit (ab 0) 288 ∗ ptsToUninit (ab 0 + 288#64) 16) = ptsToUninit (ab 0) 304 :=
      AtomSep.ptsToUninit_merge_step (by omega)
    refine hb_step (Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hm288))
      (AtomSep.bupd_intro _))) ?_
    refine hb_step (Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _
      (hstep (m := 304) (n := 16) hlen16 (by omega))) (AtomSep.bupd_frame_r _ _))) ?_
    refine hb_step (Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _
      (hstep (m := 320) (n := 16) hlen16 (by omega))) (AtomSep.bupd_frame_r _ _))) ?_
    refine hb_step (Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _
      (hstep (m := 336) (n := 16) hlen16 (by omega))) (AtomSep.bupd_frame_r _ _))) ?_
    refine hb_step (Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _
      (hstep (m := 352) (n := 16) hlen16 (by omega))) (AtomSep.bupd_frame_r _ _))) ?_
    refine AtomSep.bupd_intro _ |> Entails.trans ?_
    rw [show midAllocaRes arm64V4Arch.logic bug25ComputeMac_l2.allocas ab =
          (⌜(ab 0).toNat + 400 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 400 ∗ AtomSep.emp) from
        allocaRes_singleton _ ab,
        AtomSep.sepConj_emp]
    refine AtomSep.pure_sepConj_intro_left habBnd (Entails.of_eq ?_)
    exact AtomSep.ptsToUninit_merge_step (by omega)
  refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ h400_reclaim)
    (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)))
  have hsret0 : Val.encodeLE MemW.w64 (Val.int W.w64 0xfffffffffffffffe#64) = leBytes64 resultOkNeg2Word := rfl
  have hsret8 :
      ptsTo (sretPtr + 8#64) .full
        (Val.encodeLE MemW.w64
          (evalCorePureOp
            ((progArch arm64V4Arch .erased cmProg (cmExt F m) { tlsBase := tp } (fun o _ => onExit o)).symAddr (cmExt F m))
            ab
            ((progArch arm64V4Arch .erased cmProg (cmExt F m) { tlsBase := tp } (fun o _ => onExit o)).tlsBase { tlsBase := tp })
            (.un .bswap .w64)
            [evalCorePureOp
              ((progArch arm64V4Arch .erased cmProg (cmExt F m) { tlsBase := tp } (fun o _ => onExit o)).symAddr (cmExt F m))
              ab
              ((progArch arm64V4Arch .erased cmProg (cmExt F m) { tlsBase := tp } (fun o _ => onExit o)).tlsBase { tlsBase := tp })
              (.bin .or .w64)
              [evalCorePureOp
                ((progArch arm64V4Arch .erased cmProg (cmExt F m) { tlsBase := tp } (fun o _ => onExit o)).symAddr (cmExt F m))
                ab
                ((progArch arm64V4Arch .erased cmProg (cmExt F m) { tlsBase := tp } (fun o _ => onExit o)).tlsBase { tlsBase := tp })
                (.zext .w32 .w64)
                [Val.decodeLE .w32 (List.take MemW.w32.bytes (List.drop 4 (shaStateBytes (F opadSt outerBlk))))],
               evalCorePureOp
                ((progArch arm64V4Arch .erased cmProg (cmExt F m) { tlsBase := tp } (fun o _ => onExit o)).symAddr (cmExt F m))
                ab
                ((progArch arm64V4Arch .erased cmProg (cmExt F m) { tlsBase := tp } (fun o _ => onExit o)).tlsBase { tlsBase := tp })
                (.bin .shl .w64)
                [evalCorePureOp
                  ((progArch arm64V4Arch .erased cmProg (cmExt F m) { tlsBase := tp } (fun o _ => onExit o)).symAddr (cmExt F m))
                  ab
                  ((progArch arm64V4Arch .erased cmProg (cmExt F m) { tlsBase := tp } (fun o _ => onExit o)).tlsBase { tlsBase := tp })
                  (.zext .w32 .w64)
                  [Val.decodeLE .w32 (List.take MemW.w32.bytes (List.drop 0 (shaStateBytes (F opadSt outerBlk))))],
                 Val.int W.w64 32#64]]])) =
      ptsTo (sretPtr + 8#64) .full (hmacSha256Trunc8 F key data) := by
    apply congrArg (ptsTo (sretPtr + 8#64) .full)
    change leBytes64 (bvBswap W.w64
      (BitVec.zeroExtend 64 (word32OfBytesLE (List.take 4 (List.drop 4 (shaStateBytes (F opadSt outerBlk)))) 0) |||
       BitVec.zeroExtend 64 (word32OfBytesLE (List.take 4 (List.drop 0 (shaStateBytes (F opadSt outerBlk)))) 0) <<< 32)) = _
    rw [bvBswap_w64_eq_rev64, outerSt_u32_trunc8 (F opadSt outerBlk)]
    have hfin := hmacFinalize_eq_hmacWith F key data
    dsimp only at hfin
    unfold hmacSha256Trunc8
    rw [← hfin]
    simp only [opadSt, outerBlk, outerHi, innerSt, rem, inner0, nblk, List.append_assoc]
  rw [hsret0]
  refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hsret8)) ?_)
  dsimp only [matchGprList]; unfold ptsToU64 resultOkNeg2Word; sep_perm

private theorem cm_finalize_b30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64)
    (sretPtr : BitVec 64) (key data bs : List (BitVec 8)) (pa sa : Nat) (R : SepProp)
    (hab16 : (ab 0).toNat % 16 = 0) (habBnd : (ab 0).toNat + 400 ≤ 2 ^ 64)
    (hdataLt : data.length < 2 ^ 59) (hbs144 : bs.length = 144) (hge56 : ¬ data.length % 64 < 56) :
    let pos := data.length % 64
    let nblk := data.length / 64
    let rem := data.drop (64 * nblk)
    let inner0 := (chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key))
    let blk1 := rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8
    (R ∗ ptsToUninit sretPtr 48 ∗ ptsTo (ab 0) .full bs ∗
      ptsTo (ab 0 + 144#64) .full blk1 ∗
      ptsTo (ab 0 + 208#64) .full (shaStateBytes inner0) ∗
      ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 (1 + nblk)) ∗
      ptsTo (ab 0 + 248#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F key))) ∗
      ptsToU64 (ab 0 + 280#64) .full 1#64 ∗
      ptsToUninit (ab 0 + 288#64) 112 ∗ m.Heap pa sa) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased cmProg (cmExt F m) { tlsBase := tp } (fun o _ => onExit o))
      .erased (cmExt F m) { tlsBase := tp } bug25ComputeMac_l2 ab
      (fun rv => |==> (midAllocaRes arm64V4Arch.logic bug25ComputeMac_l2.allocas ab ∗
        matchGprList 1 rv (fun _ => R ∗
          ptsToU64 sretPtr .full resultOkNeg2Word ∗
          ptsTo (sretPtr + 8#64) .full (hmacSha256Trunc8 F key data) ∗
          ptsToUninit (sretPtr + 16#64) 32 ∗ m.Heap pa sa)))
      (fun _ => ⌜False⌝) (fun o _ => onExit o)
      30 [.int .w64 sretPtr, .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 144#64),
          .int .w64 128#64, .int .w64 (BitVec.ofNat 64 pos),
          .int .w64 (BitVec.ofNat 64 (1 + nblk)), .int .w64 (ab 0 + 144#64)] := by
  dsimp only
  set pos := data.length % 64
  set nblk := data.length / 64
  set rem := data.drop (64 * nblk)
  set inner0 := (chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key))
  set blk1 := rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8
  have hpos64 : pos < 64 := Nat.mod_lt _ (by decide +kernel)
  have hremLen : rem.length = pos := by simp [rem, nblk, pos]; omega
  have hblk1_64 : blk1.length = 64 := by simp [blk1, hremLen]; omega
  have h208_f := ab_off_facts hab16 habBnd 208 32 (by omega)
  have h304_f := ab_off_facts hab16 habBnd 304 64 (by omega)
  prog_alloca_split (ab 0 + 288#64) into [16, 16, 16, 16, 16, 32]
  rw [show ab 0 + 288#64 + 16#64 = ab 0 + 304#64 by bv_omega,
      show ab 0 + 288#64 + 32#64 = ab 0 + 320#64 by bv_omega,
      show ab 0 + 288#64 + 48#64 = ab 0 + 336#64 by bv_omega,
      show ab 0 + 288#64 + 64#64 = ab 0 + 352#64 by bv_omega,
      show ab 0 + 288#64 + 80#64 = ab 0 + 368#64 by bv_omega]
  prog_enter
  prog_steps_block
  rw [show ab 0 + 160#64 = (ab 0 + 144#64) + 16#64 by bv_omega]
  prog_steps_block
  rw [show ab 0 + 176#64 = (ab 0 + 144#64) + 32#64 by bv_omega]
  prog_steps_block
  rw [Val.encodeLE_decodeLE .w128 (by simp [hblk1_64, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [hblk1_64, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [hblk1_64, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [hblk1_64, MemW.bytes])]
  have hmerge304 := merge_take16_4 (ab 0 + 304#64) blk1 hblk1_64
  refine Entails.trans (by
    rw [show ab 0 + 320#64 = ab 0 + 304#64 + 16#64 by bv_omega,
        show ab 0 + 336#64 = ab 0 + 304#64 + 32#64 by bv_omega,
        show ab 0 + 352#64 = ab 0 + 304#64 + 48#64 by bv_omega]
    sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hmerge304)) ?_)
  prog_ext_call! (cmExt_sha256 F m pa sa (ab 0 + 208#64) (ab 0 + 304#64) .full inner0 1 blk1) => _r_c0
  · exact ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, by simpa using hblk1_64,
      h208_f.2.2 (by decide +kernel), h208_f.2.1, by rw [hblk1_64]; exact h304_f.2.1⟩
  rw [chunks64_exact_one blk1 hblk1_64, List.foldl_cons, List.foldl_nil]
  prog_steps_block
  refine Entails.trans (by sep_perm) (lhs_bupd_store (ptsTo_demote_eq (ab 0 + 144#64) blk1 hblk1_64) ?_)
  prog_alloca_split (ab 0 + 144#64) into [16, 16, 16, 8, 8]
  rw [show ab 0 + 144#64 + 16#64 = ab 0 + 160#64 by bv_omega,
      show ab 0 + 144#64 + 32#64 = ab 0 + 176#64 by bv_omega,
      show ab 0 + 144#64 + 48#64 = ab 0 + 192#64 by bv_omega,
      show ab 0 + 144#64 + 56#64 = ab 0 + 200#64 by bv_omega]
  prog_steps_block
  have hz56 : (ptsTo (ab 0 + 144#64) .full (Val.encodeLE MemW.w128 (Val.v128 0#128)) ∗
      ptsTo (ab 0 + 160#64) .full (Val.encodeLE MemW.w128 (Val.v128 0#128)) ∗
      ptsTo (ab 0 + 176#64) .full (Val.encodeLE MemW.w128 (Val.v128 0#128)) ∗
      ptsTo (ab 0 + 192#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 0#64))) =
      ptsTo (ab 0 + 144#64) .full (List.replicate 56 0#8) := by
    rw [show Val.encodeLE MemW.w128 (Val.v128 0#128) = List.replicate 16 0#8 by decide +kernel,
        show Val.encodeLE MemW.w64 (Val.int W.w64 0#64) = List.replicate 8 0#8 by decide +kernel,
        show ab 0 + 160#64 = ab 0 + 144#64 + 16#64 by bv_omega,
        show ab 0 + 176#64 = ab 0 + 144#64 + 32#64 by bv_omega,
        show ab 0 + 192#64 = ab 0 + 144#64 + 48#64 by bv_omega]
    simp only [← sepConj_assoc]
    rw [ptsTo_merge_at (ab 0 + 144#64) .full _ _ 16 (by decide +kernel) (by decide +kernel),
        ptsTo_merge_at (ab 0 + 144#64) .full _ _ 32 (by decide +kernel) (by decide +kernel),
        ptsTo_merge_at (ab 0 + 144#64) .full _ _ 48 (by decide +kernel) (by decide +kernel)]
    rfl
  have h288_bupd : (ptsToUninit (ab 0 + 288#64) 16 ∗ ptsTo (ab 0 + 304#64) .full blk1 ∗
      ptsToUninit (ab 0 + 368#64) 32) ⊢ |==> ptsToUninit (ab 0 + 288#64) 112 := by
    refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _
      (ptsTo_demote_eq (ab 0 + 304#64) blk1 hblk1_64)) (Entails.trans (AtomSep.bupd_frame_r _ _)
        (bupd_mono (Entails.trans (by sep_perm) (Entails.of_eq ?_)))))
    rw [← sepConj_assoc, show ab 0 + 304#64 = ab 0 + 288#64 + 16#64 by bv_omega,
        AtomSep.sepConj_comm (ptsToUninit (ab 0 + 288#64 + 16#64) 64),
        AtomSep.ptsToUninit_merge_step (by decide +kernel) (base := ab 0 + 288#64) (m := 16) (n := 64),
        show ab 0 + 368#64 = ab 0 + 288#64 + 80#64 by bv_omega,
        AtomSep.ptsToUninit_merge_step (by decide +kernel) (base := ab 0 + 288#64) (m := 80) (n := 32)]
  refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hz56)) ?_)
  refine Entails.trans (by sep_perm)
    (cm_finalize_b31 F m tp ab sretPtr key data bs (List.replicate 56 0#8) (F inner0 blk1) pa sa R
      (ptsToUninit (ab 0 + 200#64) 8)
      (ptsToUninit (ab 0 + 288#64) 16 ∗ ptsTo (ab 0 + 304#64) .full blk1 ∗ ptsToUninit (ab 0 + 368#64) 32)
      hab16 habBnd hdataLt hbs144 (by decide +kernel) (AtomSep.bupd_intro _) h288_bupd (by
        unfold sha256FinalizeState
        have hremLen' : (data.drop (64 * (data.length / 64))).length = pos := hremLen
        simp only [hremLen', hge56, ↓reduceIte, blk1, List.append_assoc]
        have hdiv : 64 * (data.length / 64) + data.length % 64 = data.length := Nat.div_add_mod data.length 64
        rw [show (1 + data.length / 64) * 512 + data.length % 64 * 8 = 8 * (64 + data.length) by omega]))

private theorem cm_finalize_b29 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64)
    (sretPtr : BitVec 64) (key data pad : List (BitVec 8)) (pa sa : Nat) (R : SepProp)
    (hab16 : (ab 0).toNat % 16 = 0) (habBnd : (ab 0).toNat + 400 ≤ 2 ^ 64)
    (hpad : pad.length = 63 - data.length % 64) (hdataLt : data.length < 2 ^ 59) :
    (R ∗ ptsToUninit sretPtr 48 ∗
      ptsTo (ab 0) .full (hmacSha256Bytes F key data pad) ∗
      ptsToUninit (ab 0 + 144#64) 256 ∗ m.Heap pa sa) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased cmProg (cmExt F m) { tlsBase := tp } (fun o _ => onExit o))
      .erased (cmExt F m) { tlsBase := tp } bug25ComputeMac_l2 ab
      (fun rv => |==> (midAllocaRes arm64V4Arch.logic bug25ComputeMac_l2.allocas ab ∗
        matchGprList 1 rv (fun _ => R ∗
          ptsToU64 sretPtr .full resultOkNeg2Word ∗
          ptsTo (sretPtr + 8#64) .full (hmacSha256Trunc8 F key data) ∗
          ptsToUninit (sretPtr + 16#64) 32 ∗ m.Heap pa sa)))
      (fun _ => ⌜False⌝)
      (fun o _ => onExit o)
      29 [.int .w64 sretPtr, .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 144#64)] := by
  set pos := data.length % 64
  set nblk := data.length / 64
  set rem := data.drop (64 * nblk)
  set inner0 := (chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key))
  set opadSt := F sha256IV (hmacOpadBlock F key)
  set bs := hmacSha256Bytes F key data pad
  have hpos64 : pos < 64 := Nat.mod_lt _ (by decide +kernel)
  have hremLen : rem.length = pos := by simp [rem, pos, nblk]; omega
  have hbs144 : bs.length = 144 := hmacSha256Bytes_length F key data pad hpad
  have h16_96 : (List.take 16 (List.drop 96 bs)).length = 16 := by simp [hbs144]
  have h16_48 : (List.take 16 (List.drop 48 bs)).length = 16 := by simp [hbs144]
  have h144_f := ab_off_facts hab16 habBnd 144 256 (by omega)
  prog_alloca_split (ab 0 + 144#64) into [16, 16, 16, 16, 16, 16, 16, 16, 16, 112]
  rw [show ab 0 + 144#64 + 16#64 = ab 0 + 160#64 by bv_omega,
      show ab 0 + 144#64 + 32#64 = ab 0 + 176#64 by bv_omega,
      show ab 0 + 144#64 + 48#64 = ab 0 + 192#64 by bv_omega,
      show ab 0 + 144#64 + 64#64 = ab 0 + 208#64 by bv_omega,
      show ab 0 + 144#64 + 80#64 = ab 0 + 224#64 by bv_omega,
      show ab 0 + 144#64 + 96#64 = ab 0 + 240#64 by bv_omega,
      show ab 0 + 144#64 + 112#64 = ab 0 + 256#64 by bv_omega,
      show ab 0 + 144#64 + 128#64 = ab 0 + 272#64 by bv_omega,
      show ab 0 + 144#64 + 144#64 = ab 0 + 288#64 by bv_omega]
  prog_enter
  prog_steps_block
  simp only [MemW.bytes]
  rw [Val.encodeLE_decodeLE .w128 (by simp [hbs144, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [hbs144, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [hbs144, MemW.bytes])]
  prog_steps_block
  simp only [MemW.bytes]
  rw [Val.encodeLE_decodeLE .w128 (by simp [hbs144, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [hbs144, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [hbs144, MemW.bytes])]
  rw [show ab 0 + 207#64 = (ab 0 + 192#64) + 15#64 by bv_omega]
  prog_steps_block
  rw [hmacSha256Bytes_byte63 F key data pad hpad, hmacSha256Bytes_u64_96 F key data pad hpad,
      Val.encodeLE_decodeLE .w128 (by simp [hbs144, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [hbs144, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [hbs144, MemW.bytes])]
  have hmerge144 := merge_take16_9 (ab 0 + 144#64) bs hbs144
  have hsplit144 := split_hmacSha256Bytes_at F (ab 0 + 144#64) key data pad hpad
  have hpos_zx : BitVec.zeroExtend 64 (BitVec.ofNat 8 pos) = BitVec.ofNat 64 pos := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pos < 2 ^ 8), Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64)]
  have hxor63 : (BitVec.ofNat 64 pos ^^^ 63#64) = BitVec.ofNat 64 (63 - pos) := by
    have h1 := eor63_of_lt64 hpos64; rwa [hpos_zx] at h1
  rw [hpos_zx, hxor63]
  refine Entails.trans (by
    rw [show ab 0 + 160#64 = ab 0 + 144#64 + 16#64 by bv_omega,
        show ab 0 + 176#64 = ab 0 + 144#64 + 32#64 by bv_omega,
        show ab 0 + 192#64 = ab 0 + 144#64 + 48#64 by bv_omega,
        show ab 0 + 208#64 = ab 0 + 144#64 + 64#64 by bv_omega,
        show ab 0 + 224#64 = ab 0 + 144#64 + 80#64 by bv_omega,
        show ab 0 + 240#64 = ab 0 + 144#64 + 96#64 by bv_omega,
        show ab 0 + 256#64 = ab 0 + 144#64 + 112#64 by bv_omega,
        show ab 0 + 272#64 = ab 0 + 144#64 + 128#64 by bv_omega]
    sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hmerge144)) ?_)
  rw [hsplit144, show ab 0 + 144#64 + 64#64 = ab 0 + 208#64 by bv_omega,
      show ab 0 + 144#64 + 96#64 = ab 0 + 240#64 by bv_omega,
      show ab 0 + 144#64 + 104#64 = ab 0 + 248#64 by bv_omega,
      show ab 0 + 144#64 + 136#64 = ab 0 + 280#64 by bv_omega]
  refine Entails.trans (by sep_perm) (lhs_bupd_store
    (demote_pad1_at (ab 0 + 144#64) pad pos hpos64 hpad (by have := h144_f.1; have := h144_f.2.1; omega)) ?_)
  prog_steps_block
  rw [show ab 0 + 144#64 + BitVec.ofNat 64 pos + 1#64 = ab 0 + 144#64 + BitVec.ofNat 64 (pos + 1) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show ptsToUninit (ab 0 + 144#64 + BitVec.ofNat 64 (pos + 1)) (63 - pos) =
        ptsToUninit (ab 0 + 144#64 + BitVec.ofNat 64 (pos + 1)) (BitVec.ofNat 64 (63 - pos)).toNat by
        congr 1; simp [BitVec.toNat_ofNat]; omega]
  prog_ext_call! (cmExt_memset F m) => _r_ms
  · have h144a := h144_f.1; have h144b := h144_f.2.1
    have hadd : (ab 0 + 144#64 + BitVec.ofNat 64 (pos + 1)).toNat = (ab 0).toNat + 144 + (pos + 1) := by
      rw [BitVec.toNat_add, h144a, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 63 - pos < 2 ^ 64)]; omega
  prog_steps_block
  rw [show (BitVec.ofNat 64 (63 - pos)).toNat = 63 - pos by simp [BitVec.toNat_ofNat]; omega,
      show BitVec.truncate 8 0#64 = 0#8 by decide +kernel,
      show Val.encodeLE MemW.w8 (Val.int W.w8 128#8) = [0x80#8] by decide +kernel]
  have hm64 := merge_rem_pad80_at (ab 0 + 144#64) (ab 0 + 144#64 + BitVec.ofNat 64 pos)
    (ab 0 + 144#64 + BitVec.ofNat 64 (pos + 1)) rem pos rfl rfl hremLen hpos64
  refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hm64)) ?_)
  refine Entails.trans (by sep_perm) (sep_drop_pure (φ := _r_ms = ab 0 + 144#64 + BitVec.ofNat 64 (pos + 1)) ?_)
  by_cases hlt56 : pos < 56
  · have hult_t : (7#64).ult (BitVec.ofNat 64 (63 - pos)) = true := by
      simp only [BitVec.ult, decide_eq_true_eq, show (7#64 : BitVec 64).toNat = 7 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 63 - pos < 2 ^ 64)]; omega
    rw [hult_t]; simp only [↓reduceIte]
    set blkIn := rem ++ [0x80#8] ++ List.replicate (55 - pos) 0#8
    have hblkIn56 : blkIn.length = 56 := by simp [blkIn, hremLen]; omega
    have hsplit56_8 : rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8 = blkIn ++ List.replicate 8 0#8 := by
      rw [show 63 - pos = (55 - pos) + 8 by omega, List.replicate_add, ← List.append_assoc]
    rw [hsplit56_8, ptsTo_append (by simp [hblkIn56]), hblkIn56,
        show ab 0 + 144#64 + 56#64 = ab 0 + 200#64 by bv_omega]
    refine Entails.trans (by sep_perm)
      (cm_finalize_b31 F m tp ab sretPtr key data bs blkIn inner0 pa sa R
        (ptsTo (ab 0 + 200#64) .full (List.replicate 8 0#8)) (ptsToUninit (ab 0 + 288#64) 112)
        hab16 habBnd hdataLt hbs144 hblkIn56
        (ptsTo_demote_eq (ab 0 + 200#64) (List.replicate 8 0#8) (by decide +kernel))
        (AtomSep.bupd_intro _) (by
          unfold sha256FinalizeState
          have hremLen' : (data.drop (64 * (data.length / 64))).length = pos := hremLen
          simp only [hremLen', hlt56, ↓reduceIte, blkIn, List.append_assoc]
          have hdiv : 64 * (data.length / 64) + data.length % 64 = data.length := Nat.div_add_mod data.length 64
          rw [show (1 + data.length / 64) * 512 + data.length % 64 * 8 = 8 * (64 + data.length) by omega]))
  · have hult_f : (7#64).ult (BitVec.ofNat 64 (63 - pos)) = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not, show (7#64 : BitVec 64).toNat = 7 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 63 - pos < 2 ^ 64)]; omega
    rw [hult_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm)
      (cm_finalize_b30 F m tp ab sretPtr key data bs pa sa R
        hab16 habBnd hdataLt hbs144 hlt56)

/-! ## 5. Message Tail (`b20..b28`), Receiver Serialization (`b12..b19`), & `bug25_compute_mac_ok` -/

private theorem cm_msg_b20 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64)
    (sretPtr msgPtr rPtr : BitVec 64) (dqMsg : Dfrac)
    (key ids66 : List (BitVec 8)) (b0 : BitVec 8) (msg1 pad61 rBs : List (BitVec 8))
    (pa sa : Nat) (R : SepProp)
    (hab16 : (ab 0).toNat % 16 = 0) (habBnd : (ab 0).toNat + 400 ≤ 2 ^ 64)
    (hids66 : ids66.length = 66) (hpad61 : pad61.length = 61) (hrBs33 : rBs.length = 33)
    (hmsg1Nw : (msgPtr + 1#64).toNat + msg1.length ≤ 2 ^ 64)
    (hmsgLt : (b0 :: msg1).length < 2 ^ 58)
    (hrPtrNe : rPtr ≠ 0#64) :
    let inner1 := (chunks64 (ids66.take 64)).foldl F (F sha256IV (hmacIpadBlock F key))
    let opadSt := F sha256IV (hmacOpadBlock F key)
    let pa' := pa + freePhysRefund 33
    (R ∗ ptsToUninit sretPtr 48 ∗
      ptsTo (ab 0) .full (ids66.drop 64) ∗ ptsTo (ab 0 + 2#64) .full pad61 ∗
      ptsTo (ab 0 + 63#64) .full [2#8] ∗
      ptsTo (ab 0 + 64#64) .full (shaStateBytes inner1) ∗
      ptsToU64 (ab 0 + 96#64) .full 2#64 ∗
      ptsTo (ab 0 + 104#64) .full (shaStateBytes opadSt) ∗
      ptsToU64 (ab 0 + 136#64) .full 1#64 ∗
      ptsToUninit (ab 0 + 144#64) 256 ∗
      ptsTo rPtr .full rBs ∗ m.Block rPtr 33 ∗
      ptsTo (msgPtr + 1#64) dqMsg msg1 ∗ m.Heap pa sa) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased cmProg (cmExt F m) { tlsBase := tp } (fun o _ => onExit o))
      .erased (cmExt F m) { tlsBase := tp } bug25ComputeMac_l2 ab
      (fun rv => |==> (midAllocaRes arm64V4Arch.logic bug25ComputeMac_l2.allocas ab ∗
        matchGprList 1 rv (fun _ => R ∗ ptsTo (msgPtr + 1#64) dqMsg msg1 ∗
          ptsToU64 sretPtr .full resultOkNeg2Word ∗
          ptsTo (sretPtr + 8#64) .full (hmacSha256Trunc8 F key (ids66 ++ msg1)) ∗
          ptsToUninit (sretPtr + 16#64) 32 ∗ m.Heap pa' sa)))
      (fun _ => ⌜False⌝) (fun o _ => onExit o)
      20 [.int .w64 sretPtr, .int .w64 (ab 0 + 400#64), .int .w64 msgPtr,
          .int .w64 (BitVec.ofNat 64 (b0 :: msg1).length), .int .w64 33#64, .int .w64 rPtr,
          .int .w64 (ab 0 + 144#64), .int .w64 (ab 0)] := by
  dsimp only
  rw [← AtomSep.sepConj_assoc R (ptsTo (msgPtr + 1#64) dqMsg msg1)]
  set inner1 := (chunks64 (ids66.take 64)).foldl F (F sha256IV (hmacIpadBlock F key))
  set opadSt := F sha256IV (hmacOpadBlock F key)
  set pa' := pa + freePhysRefund 33
  set msgPtr1 := msgPtr + 1#64
  have hmsg1Lt : msg1.length < 2 ^ 58 := by simp only [List.length_cons] at hmsgLt; omega
  have h0_f := ab_off_facts hab16 habBnd 0 64 (by omega)
  have h64_f := ab_off_facts hab16 habBnd 64 32 (by omega)
  have hdataLt : (ids66 ++ msg1).length < 2 ^ 59 := by simp [hids66]; omega
  -- `b20`: deallocate `rPtr` -> `b21`
  prog_enter
  prog_steps_block
  refine Entails.trans (by sep_perm) (lhs_bupd_call (ptsTo_demote_eq rPtr rBs hrBs33) ?_)
  prog_ext_call! (cmExt_dealloc F m rPtr pa sa) => _
  -- `b21`: check `(b0 :: msg1).length == 0` -> false -> `b22`
  prog_enter
  prog_steps_block
  have hne0 : (BitVec.ofNat 64 (b0 :: msg1).length == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h; have := congrArg BitVec.toNat h
    simp only [List.length_cons, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : msg1.length + 1 < 2 ^ 64),
      show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
  rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- `b22`: load `pos = 2`, compute `msg.length - 1 = msg1.length` and `msgPtr + 1`, branch on `uge msg1.length 62`
  have h63_len : ([2#8] : List (BitVec 8)).length = 1 := rfl
  prog_enter
  prog_steps_block
  have hsub1 : BitVec.ofNat 64 (b0 :: msg1).length - 1#64 = BitVec.ofNat 64 msg1.length := by
    apply BitVec.eq_of_toNat_eq
    simp only [List.length_cons, BitVec.toNat_sub, BitVec.toNat_ofNat,
      show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : msg1.length + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : msg1.length < 2 ^ 64)]; omega
  rw [hsub1,
      show BitVec.zeroExtend 64 ([2#8] : List (BitVec 8))[0] = 2#64 from rfl,
      show (64#64 : BitVec 64) - 2#64 = 62#64 by decide +kernel]
  by_cases hlt62 : msg1.length < 62
  · have hbr : (62#64 : BitVec 64).ule (BitVec.ofNat 64 msg1.length) = false := by
      simp only [BitVec.ule, decide_eq_false_iff_not,
        show (62#64 : BitVec 64).toNat = 62 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : msg1.length < 2 ^ 64)]; omega
    rw [hbr]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- `b23`: copy `msg1` into `ab 0 + 2`, write `pos = 2 + msg1.length`, merge into `hmacSha256Bytes`, call `b29`
    prog_enter
    prog_steps_block
    have hpad_split : ptsTo (ab 0 + 2#64) .full pad61 =
        (ptsTo (ab 0 + 2#64) .full (pad61.take msg1.length) ∗
         ptsTo (ab 0 + 2#64 + BitVec.ofNat 64 msg1.length) .full (pad61.drop msg1.length)) := by
      conv_lhs => rw [← List.take_append_drop msg1.length pad61]
      rw [ptsTo_append (by simp [hpad61]; omega), List.length_take_of_le (by omega)]
    rw [hpad_split]
    have hdem_msg : ptsTo (ab 0 + 2#64) .full (pad61.take msg1.length) ⊢
        |==> ptsToUninit (ab 0 + 2#64) (BitVec.ofNat 64 msg1.length).toNat :=
      ptsTo_demote_eq (ab 0 + 2#64) _ (by rw [List.length_take_of_le (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    refine Entails.trans (by sep_perm) (lhs_bupd_call hdem_msg ?_)
    prog_ext_call! (cmExt_memcpy F m dqMsg msg1) => _r_mc
    · have h2_f := ab_off_facts hab16 habBnd 2 61 (by omega)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : msg1.length < 2 ^ 64)]
      exact ⟨trivial, by have := h2_f.1; have := h2_f.2.1; omega, hmsg1Nw⟩
    refine Entails.trans (by sep_perm) (sep_drop_pure (φ := _r_mc = ab 0 + 2#64) ?_)
    prog_steps_block
    have hb63 : (ptsTo (ab 0) .full (ids66.drop 64) ∗ ptsTo (ab 0 + 2#64) .full msg1 ∗
        ptsTo (ab 0 + 2#64 + BitVec.ofNat 64 msg1.length) .full (pad61.drop msg1.length)) =
        ptsTo (ab 0) .full (ids66.drop 64 ++ msg1 ++ pad61.drop msg1.length) := by
      have hd2 : (ids66.drop 64).length = 2 := by simp [hids66]
      rw [← sepConj_assoc,
          ptsTo_merge_at (ab 0) .full _ _ 2 hd2 (by omega),
          show ab 0 + 2#64 + BitVec.ofNat 64 msg1.length = ab 0 + BitVec.ofNat 64 (2 + msg1.length) by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add],
          ptsTo_merge_at (ab 0) .full _ _ (2 + msg1.length) (by simp [hd2]) (by simp [hpad61]; omega)]
    have hpos_b : Val.encodeLE MemW.w8
        (Val.int W.w8 (BitVec.truncate 8 (2#32 + BitVec.truncate 32 (BitVec.ofNat 64 msg1.length)))) =
        [BitVec.ofNat 8 (2 + msg1.length)] := by
      unfold Val.encodeLE
      apply congrArg (fun x => [x]); apply BitVec.eq_of_toNat_eq
      simp only [Val.asInt, ↓reduceDIte, W.bits, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_add, BitVec.toNat_ofNat, show (2#32 : BitVec 32).toNat = 2 from rfl]
      omega
    rw [hpos_b]
    have hm144 := merge_hmac144_at (ab 0) (ids66.drop 64 ++ msg1 ++ pad61.drop msg1.length)
      (BitVec.ofNat 8 (2 + msg1.length)) inner1 2#64 opadSt (by simp [hids66, hpad61]; omega)
    rw [hmacSha256Bytes_lt62 F key ids66 msg1 pad61 hids66 hlt62] at hm144
    refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hb63)) ?_)
    refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hm144)) ?_)
    exact Entails.trans (by sep_perm)
      (cm_finalize_b29 F m tp ab sretPtr key (ids66 ++ msg1) (pad61.drop msg1.length) pa' sa
        (R ∗ ptsTo msgPtr1 dqMsg msg1) hab16 habBnd
        (by simp [hids66, hpad61]; omega) hdataLt)
  · have hge62 : 62 ≤ msg1.length := Nat.le_of_not_lt hlt62
    have hbr : (62#64 : BitVec 64).ule (BitVec.ofNat 64 msg1.length) = true := by
      simp only [BitVec.ule, decide_eq_true_eq,
        show (62#64 : BitVec 64).toNat = 62 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : msg1.length < 2 ^ 64)]; omega
    rw [hbr]; simp only [↓reduceIte]
    -- `b24` (`pos = 2 ≠ 0`) -> `b25`: copy `msg1.take 62`, compress `blk1`, `nblk := 3`, `pos := 0` -> `b26`
    prog_enter
    prog_steps_block
    prog_enter
    prog_steps_block
    have hmsg_s1 : ptsTo msgPtr1 dqMsg msg1 =
        (ptsTo msgPtr1 dqMsg (msg1.take 62) ∗ ptsTo (msgPtr1 + 62#64) dqMsg (msg1.drop 62)) := by
      conv_lhs => rw [← List.take_append_drop 62 msg1]
      rw [ptsTo_append (by simp; omega), List.length_take_of_le hge62]
    have hdem_62 : (ptsTo (ab 0 + 2#64) .full pad61 ∗ ptsTo (ab 0 + 63#64) .full [2#8]) ⊢
        |==> ptsToUninit (ab 0 + 2#64) (62#64 : BitVec 64).toNat := by
      refine Entails.trans (AtomSep.sepConj_mono (ptsTo_demote_eq (ab 0 + 2#64) pad61 hpad61)
        (ptsTo_demote_eq (ab 0 + 63#64) [2#8] rfl)) (Entails.trans (AtomSep.bupd_sepConj _ _)
          (bupd_mono (Entails.of_eq ?_)))
      rw [show ab 0 + 63#64 = ab 0 + 2#64 + 61#64 by bv_omega]
      exact AtomSep.ptsToUninit_merge_step (by decide +kernel) (base := ab 0 + 2#64) (m := 61) (n := 1)
    conv_lhs => rw [hmsg_s1]
    refine Entails.trans (by sep_perm) (lhs_bupd_call hdem_62 ?_)
    prog_ext_call! (cmExt_memcpy F m dqMsg (msg1.take 62)) => _r_mc1
    · have h2_f := ab_off_facts hab16 habBnd 2 62 (by omega)
      simp only [show (62#64 : BitVec 64).toNat = 62 from rfl]
      exact ⟨by simp [List.length_take_of_le hge62], by have := h2_f.1; have := h2_f.2.1; omega,
        by change msgPtr1.toNat + 62 ≤ 2 ^ 64; omega⟩
    refine Entails.trans (by sep_perm) (sep_drop_pure (φ := _r_mc1 = ab 0 + 2#64) ?_)
    set blk1 := ids66.drop 64 ++ msg1.take 62
    have hblk1_64 : blk1.length = 64 := by simp [blk1, hids66, List.length_take_of_le hge62]
    have hm_blk1 : (ptsTo (ab 0) .full (ids66.drop 64) ∗ ptsTo (ab 0 + 2#64) .full (msg1.take 62)) =
        ptsTo (ab 0) .full blk1 :=
      ptsTo_merge_at (ab 0) .full _ _ 2 (by simp [hids66]) (by simp [List.length_take_of_le hge62])
    refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hm_blk1)) ?_)
    conv_lhs => unfold ptsToU64
    have h96_len : (leBytes64 2#64).length = 8 := AtomSep.Pure.leBytes64_length _
    prog_steps_block
    rw [evalAdd_decodeLE_leBytes64, show (2#64 : BitVec 64) + 1#64 = 3#64 by decide +kernel]
    prog_ext_call! (cmExt_sha256 F m pa' sa (ab 0 + 64#64) (ab 0) .full inner1 1 blk1) => _r_c1
    · exact ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, by simpa using hblk1_64,
        h64_f.2.2 (by decide +kernel), h64_f.2.1, by rw [hblk1_64]; omega⟩
    rw [chunks64_exact_one blk1 hblk1_64, List.foldl_cons, List.foldl_nil]
    set inner2 := F inner1 blk1
    have hblk1_split : ptsTo (ab 0) .full blk1 =
        (ptsTo (ab 0) .full (blk1.take 63) ∗ ptsTo (ab 0 + 63#64) .full (blk1.drop 63)) := by
      conv_lhs => rw [← List.take_append_drop 63 blk1]
      rw [ptsTo_append (by simp [hblk1_64]), List.length_take_of_le (by omega)]
    have hblk1_d63 : (blk1.drop 63).length = 1 := by simp [hblk1_64]
    rw [hblk1_split]
    prog_steps_block
    -- `b26`: split `tail = msg1.drop 62` into `q = tail.length / 64` blocks and `r = tail.length % 64` remainder
    set tail := msg1.drop 62
    have htailLen : tail.length = msg1.length - 62 := List.length_drop
    set q := tail.length / 64
    set r := tail.length % 64
    have hqLt : q < 2 ^ 58 := by omega
    have hr64 : r < 64 := Nat.mod_lt _ (by decide +kernel)
    have hsub62 : BitVec.ofNat 64 msg1.length - 62#64 = BitVec.ofNat 64 tail.length := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, show (62#64 : BitVec 64).toNat = 62 from rfl,
        Nat.mod_eq_of_lt (by omega : msg1.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : tail.length < 2 ^ 64)]
      omega
    have hq_bv : BitVec.ofNat 64 tail.length >>> 6 = BitVec.ofNat 64 q := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : tail.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : q < 2 ^ 64), Nat.shiftRight_eq_div_pow]; rfl
    have h64q_bv : BitVec.ofNat 64 tail.length &&& 9223372036854775744#64 = BitVec.ofNat 64 (64 * q) := by
      have hlt63 : BitVec.ofNat 64 tail.length < 0x8000000000000000#64 := by
        simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tail.length < 2 ^ 64),
          show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 by decide +kernel]; omega
      have hsh : (BitVec.ofNat 64 tail.length &&& 9223372036854775744#64) =
          (BitVec.ofNat 64 tail.length >>> 6) <<< 6 := by
        generalize BitVec.ofNat 64 tail.length = x at hlt63 ⊢; bv_solve
      rw [hsh, hq_bv]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : q < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 64 * q < 2 ^ 64),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : q * 2 ^ 6 < 2 ^ 64)]; omega
    have hr_bv : BitVec.ofNat 64 tail.length &&& 63#64 = BitVec.ofNat 64 r := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : tail.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega : r < 2 ^ 64),
        show (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 by decide +kernel, Nat.and_two_pow_sub_one_eq_mod]
      rfl
    prog_enter
    prog_steps_block
    rw [hsub62, hq_bv, h64q_bv, hr_bv]
    -- Shared continuation for `b28`
    have hb28 :
        (R ∗ ptsToUninit sretPtr 48 ∗
          ptsTo (ab 0) .full (blk1.take 63) ∗ ptsTo (ab 0 + 63#64) .full [0#8] ∗
          ptsTo (ab 0 + 64#64) .full (shaStateBytes ((chunks64 (tail.take (64 * q))).foldl F inner2)) ∗
          ptsToU64 (ab 0 + 96#64) .full (3#64 + BitVec.ofNat 64 q) ∗
          ptsTo (ab 0 + 104#64) .full (shaStateBytes opadSt) ∗
          ptsToU64 (ab 0 + 136#64) .full 1#64 ∗
          ptsToUninit (ab 0 + 144#64) 256 ∗
          ptsTo msgPtr1 dqMsg (msg1.take 62) ∗
          ptsTo (msgPtr1 + 62#64) dqMsg (tail.take (64 * q)) ∗
          ptsTo (msgPtr1 + 62#64 + BitVec.ofNat 64 (64 * q)) dqMsg (tail.drop (64 * q)) ∗
          m.Heap pa' sa) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased cmProg (cmExt F m) { tlsBase := tp } (fun o _ => onExit o))
          .erased (cmExt F m) { tlsBase := tp } bug25ComputeMac_l2 ab
          (fun rv => |==> (midAllocaRes arm64V4Arch.logic bug25ComputeMac_l2.allocas ab ∗
            matchGprList 1 rv (fun _ => (R ∗ ptsTo msgPtr1 dqMsg msg1) ∗
              ptsToU64 sretPtr .full resultOkNeg2Word ∗
              ptsTo (sretPtr + 8#64) .full (hmacSha256Trunc8 F key (ids66 ++ msg1)) ∗
              ptsToUninit (sretPtr + 16#64) 32 ∗ m.Heap pa' sa)))
          (fun _ => ⌜False⌝) (fun o _ => onExit o)
          28 [.int .w64 sretPtr, .int .w64 (ab 0 + 400#64), .int .w64 (msgPtr1 + 62#64),
              .int .w64 (BitVec.ofNat 64 r), .int .w64 (BitVec.ofNat 64 (64 * q)),
              .int .w64 (ab 0 + 144#64)] := by
      have h63_0 : ([0#8] : List (BitVec 8)).length = 1 := rfl
      prog_enter
      prog_steps_block
      have hblk1_s : ptsTo (ab 0) .full (blk1.take 63) =
          (ptsTo (ab 0) .full ((blk1.take 63).take r) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 r) .full ((blk1.take 63).drop r)) := by
        conv_lhs => rw [← List.take_append_drop r (blk1.take 63)]
        rw [ptsTo_append (by simp [hblk1_64]; omega), List.length_take_of_le (by simp [hblk1_64]; omega)]
      rw [hblk1_s]
      have hdem_r : ptsTo (ab 0) .full ((blk1.take 63).take r) ⊢
          |==> ptsToUninit (ab 0) (BitVec.ofNat 64 r).toNat :=
        ptsTo_demote_eq (ab 0) _ (by
          rw [List.length_take_of_le (by simp [hblk1_64]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      refine Entails.trans (by sep_perm) (lhs_bupd_call hdem_r ?_)
      prog_ext_call! (cmExt_memcpy F m dqMsg (tail.drop (64 * q))) => _r_mc2
      · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)]
        have htd : (tail.drop (64 * q)).length = r := by simp [r, q]; omega
        have hsrcNw : (msgPtr1 + 62#64 + BitVec.ofNat 64 (64 * q)).toNat + r ≤ 2 ^ 64 := by
          by_cases hr0 : r = 0
          · rw [hr0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
          · have hdiv : 64 * q + r = tail.length := Nat.div_add_mod tail.length 64
            have h1 : (msgPtr1 + 62#64).toNat = msgPtr1.toNat + 62 := by
              rw [BitVec.toNat_add, show (62#64 : BitVec 64).toNat = 62 from rfl, Nat.mod_eq_of_lt (by omega)]
            rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
        exact ⟨htd, by have := h0_f.1; have := h0_f.2.1; omega, hsrcNw⟩
      refine Entails.trans (by sep_perm) (sep_drop_pure (φ := _r_mc2 = ab 0) ?_)
      have hmsg_re : (ptsTo msgPtr1 dqMsg (msg1.take 62) ∗
          ptsTo (msgPtr1 + 62#64) dqMsg (tail.take (64 * q)) ∗
          ptsTo (msgPtr1 + 62#64 + BitVec.ofNat 64 (64 * q)) dqMsg (tail.drop (64 * q))) =
          ptsTo msgPtr1 dqMsg msg1 := by
        have htlen : (tail.take (64 * q)).length = 64 * q := List.length_take_of_le (by omega)
        rw [ptsTo_merge_at (msgPtr1 + 62#64) dqMsg _ _ (64 * q) htlen (by simp [htailLen]; omega),
            List.take_append_drop,
            ptsTo_merge_at msgPtr1 dqMsg _ _ 62 (List.length_take_of_le hge62) (by simp [htailLen]; omega),
            List.take_append_drop]
      have h63_re : (ptsTo (ab 0) .full (tail.drop (64 * q)) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 r) .full ((blk1.take 63).drop r)) =
          ptsTo (ab 0) .full (tail.drop (64 * q) ++ (blk1.take 63).drop r) :=
        ptsTo_merge_at (ab 0) .full _ _ r (by simp [r, q]; omega) (by simp [hblk1_64]; omega)
      have hr_trunc : Val.encodeLE MemW.w8 (Val.int W.w8 (BitVec.truncate 8 (BitVec.ofNat 64 r))) =
          [BitVec.ofNat 8 r] := by
        unfold Val.encodeLE
        apply congrArg (fun x => [x]); apply BitVec.eq_of_toNat_eq
        simp only [Val.asInt, ↓reduceDIte, W.bits, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
          BitVec.toNat_ofNat]; omega
      rw [hr_trunc]
      have hm144 := merge_hmac144_at (ab 0) (tail.drop (64 * q) ++ (blk1.take 63).drop r)
        (BitVec.ofNat 8 r) ((chunks64 (tail.take (64 * q))).foldl F inner2)
        (3#64 + BitVec.ofNat 64 q) opadSt (by simp [r, q, hblk1_64]; omega)
      rw [hmacSha256Bytes_ge62 F key ids66 msg1 ((blk1.take 63).drop r) hids66 hge62] at hm144
      refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hmsg_re)) ?_)
      refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq h63_re)) ?_)
      refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hm144)) ?_)
      exact Entails.trans (by sep_perm)
        (cm_finalize_b29 F m tp ab sretPtr key (ids66 ++ msg1) ((blk1.take 63).drop r) pa' sa
          (R ∗ ptsTo msgPtr1 dqMsg msg1) hab16 habBnd
          (by simp [hids66, hblk1_64, r, htailLen]; omega) hdataLt)
    have htail_s : ptsTo (msgPtr1 + 62#64) dqMsg tail =
        (ptsTo (msgPtr1 + 62#64) dqMsg (tail.take (64 * q)) ∗
         ptsTo (msgPtr1 + 62#64 + BitVec.ofNat 64 (64 * q)) dqMsg (tail.drop (64 * q))) := by
      conv_lhs => rw [← List.take_append_drop (64 * q) tail]
      rw [ptsTo_append (by simp [htailLen]; omega), List.length_take_of_le (by omega)]
    rw [htail_s, show Val.encodeLE MemW.w8 (Val.int W.w8 0#8) = [0#8] by decide +kernel,
        show msgPtr + 63#64 = msgPtr1 + 62#64 by dsimp only [msgPtr1]; bv_omega]
    by_cases hq0 : q = 0
    · have hbeq : (BitVec.ofNat 64 q == 0#64) = true := by rw [hq0]; decide +kernel
      rw [hbeq]; simp only [↓reduceIte]
      have hq_empty : tail.take (64 * q) = [] := by rw [hq0]; simp
      have hq_fold : (chunks64 (tail.take (64 * q))).foldl F inner2 = inner2 := by rw [hq_empty]; rfl
      have hq_3 : 3#64 + BitVec.ofNat 64 q = 3#64 := by rw [hq0]; decide +kernel
      rw [hq_fold, hq_3] at hb28
      refine Entails.trans (by unfold ptsToU64; sep_perm) hb28
    · have hbeq : (BitVec.ofNat 64 q == 0#64) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64),
          show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- `b27`: load `nblk = 3`, store `3 + q`, `compress256(ab 0 + 64, msgPtr1 + 62, q)` -> `b28`
      prog_enter
      have h96_3 : (leBytes64 3#64).length = 8 := AtomSep.Pure.leBytes64_length _
      prog_steps_block
      rw [evalAdd_decodeLE_leBytes64]
      prog_ext_call! (cmExt_sha256 F m pa' sa (ab 0 + 64#64) (msgPtr1 + 62#64) dqMsg inner2 q (tail.take (64 * q))) => _r_cq
      · have hlenq : (tail.take (64 * q)).length = 64 * q := List.length_take_of_le (by omega)
        have hmsg1Nw' : msgPtr1.toNat + msg1.length ≤ 2 ^ 64 := hmsg1Nw
        have hblkNw : (msgPtr1 + 62#64).toNat + (tail.take (64 * q)).length ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, show (62#64 : BitVec 64).toNat = 62 from rfl,
              Nat.mod_eq_of_lt (by omega), hlenq]; omega
        exact ⟨rfl, rfl, rfl, by omega, hqLt, hlenq, h64_f.2.2 (by decide +kernel), h64_f.2.1, hblkNw⟩
      refine Entails.trans (by unfold ptsToU64; sep_perm) hb28

private theorem cm_recv_b12 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64)
    (sretPtr receiverIkPtr msgPtr : BitVec 64) (dqR dqMsg : Dfrac)
    (receiverIk : IdentityKey) (key sBs : List (BitVec 8)) (b0 : BitVec 8)
    (msg1 pad30 : List (BitVec 8))
    (pa sa : Nat) (R : SepProp)
    (hab16 : (ab 0).toNat % 16 = 0) (habBnd : (ab 0).toNat + 400 ≤ 2 ^ 64)
    (hsBs33 : sBs.length = 33) (hpad30 : pad30.length = 30)
    (hmsg1Nw : (msgPtr + 1#64).toNat + msg1.length ≤ 2 ^ 64)
    (hmsgLt : (b0 :: msg1).length < 2 ^ 58)
    (hpa : mallocPhysCost 33 ≤ pa) (hsa : mallocSlotsCost 33 ≤ sa) :
    let inner0 := F sha256IV (hmacIpadBlock F key)
    let opadSt := F sha256IV (hmacOpadBlock F key)
    let ids66 := sBs ++ receiverIk.publicKey.serialize
    let pa' := pa - mallocPhysCost 33 + freePhysRefund 33
    let sa' := sa - mallocSlotsCost 33
    (R ∗ ptsToUninit sretPtr 48 ∗
      ptsTo (ab 0) .full sBs ∗ ptsTo (ab 0 + 33#64) .full pad30 ∗
      ptsTo (ab 0 + 63#64) .full [33#8] ∗
      ptsTo (ab 0 + 64#64) .full (shaStateBytes inner0) ∗
      ptsToU64 (ab 0 + 96#64) .full 1#64 ∗
      ptsTo (ab 0 + 104#64) .full (shaStateBytes opadSt) ∗
      ptsToU64 (ab 0 + 136#64) .full 1#64 ∗
      ptsToUninit (ab 0 + 144#64) 256 ∗
      IdentityKeyAt receiverIkPtr dqR receiverIk ∗
      ptsTo (msgPtr + 1#64) dqMsg msg1 ∗ m.Heap pa sa) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased cmProg (cmExt F m) { tlsBase := tp } (fun o _ => onExit o))
      .erased (cmExt F m) { tlsBase := tp } bug25ComputeMac_l2 ab
      (fun rv => |==> (midAllocaRes arm64V4Arch.logic bug25ComputeMac_l2.allocas ab ∗
        matchGprList 1 rv (fun _ => R ∗
          IdentityKeyAt receiverIkPtr dqR receiverIk ∗ ptsTo (msgPtr + 1#64) dqMsg msg1 ∗
          ptsToU64 sretPtr .full resultOkNeg2Word ∗
          ptsTo (sretPtr + 8#64) .full (hmacSha256Trunc8 F key (ids66 ++ msg1)) ∗
          ptsToUninit (sretPtr + 16#64) 32 ∗ m.Heap pa' sa')))
      (fun _ => ⌜False⌝) (fun o _ => onExit o)
      12 [.int .w64 sretPtr, .int .w64 (ab 0 + 400#64), .int .w64 msgPtr,
          .int .w64 (BitVec.ofNat 64 (b0 :: msg1).length), .int .w64 receiverIkPtr,
          .int .w64 (ab 0 + 144#64)] := by
  dsimp only
  set rBs := receiverIk.publicKey.serialize
  set ids66 := sBs ++ rBs
  set inner0 := F sha256IV (hmacIpadBlock F key)
  set opadSt := F sha256IV (hmacOpadBlock F key)
  have hrBs33 : rBs.length = 33 := by simp [rBs, PublicKey.serialize]
  have hids66 : ids66.length = 66 := by simp [ids66, hsBs33, hrBs33]
  have h0_f := ab_off_facts hab16 habBnd 0 64 (by omega)
  have h33_f := ab_off_facts hab16 habBnd 33 31 (by omega)
  have h64_f := ab_off_facts hab16 habBnd 64 32 (by omega)
  prog_enter
  prog_steps_block
  unfold IdentityKeyAt
  prog_ext_call! (cmExt_pkSer F m receiverIkPtr dqR receiverIk.publicKey pa sa) => (rPtr, rLen)
  rw [boxSliceRegsOwn_33 hrBs33, AtomSep.sepConj_comm (PublicKeyAt receiverIkPtr dqR receiverIk.publicKey)]
  simp only [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, hrPtrNe, hrNw, hrLen⟩ => ?_
  subst hrLen
  have h63_len : ([33#8] : List (BitVec 8)).length = 1 := rfl
  prog_steps_block
  rw [show BitVec.zeroExtend 64 ([33#8] : List (BitVec 8))[0] = 33#64 from rfl,
      show (64#64 - 33#64 : BitVec 64) = 31#64 by decide +kernel,
      show (33#64 - 31#64 : BitVec 64) = 2#64 by decide +kernel,
      show (31#64 : BitVec 64).ule 33#64 = true by decide +kernel]
  simp only [↓reduceIte]
  -- `b15` (`33 ≠ 0` -> `b16`)
  prog_enter
  prog_steps_block
  -- `b16`: copy `rBs.take 31` into `ab 0 + 33`, compress `blk0 = ids66.take 64`, `nblk := 2`, `pos := 0` -> `b17`
  prog_enter
  prog_steps_block
  have hr_split : ptsTo rPtr .full rBs =
      (ptsTo rPtr .full (rBs.take 31) ∗ ptsTo (rPtr + 31#64) .full (rBs.drop 31)) := by
    conv_lhs => rw [← List.take_append_drop 31 rBs]
    rw [ptsTo_append (by simp [hrBs33]), List.length_take_of_le (by omega)]
  have hdem31 : (ptsTo (ab 0 + 33#64) .full pad30 ∗ ptsTo (ab 0 + 63#64) .full [33#8]) ⊢
      |==> ptsToUninit (ab 0 + 33#64) (31#64 : BitVec 64).toNat := by
    refine Entails.trans (AtomSep.sepConj_mono (ptsTo_demote_eq (ab 0 + 33#64) pad30 hpad30)
      (ptsTo_demote_eq (ab 0 + 63#64) [33#8] rfl)) (Entails.trans (AtomSep.bupd_sepConj _ _)
        (bupd_mono (Entails.of_eq ?_)))
    rw [show ab 0 + 63#64 = ab 0 + 33#64 + 30#64 by bv_omega]
    exact AtomSep.ptsToUninit_merge_step (by decide +kernel) (base := ab 0 + 33#64) (m := 30) (n := 1)
  conv_lhs => rw [hr_split]
  refine Entails.trans (by sep_perm) (lhs_bupd_call hdem31 ?_)
  prog_ext_call! (cmExt_memcpy F m .full (rBs.take 31)) => _r_mr1
  · simp only [show (31#64 : BitVec 64).toNat = 31 from rfl]
    exact ⟨by simp [List.length_take_of_le (by omega : 31 ≤ rBs.length)], h33_f.2.1, by omega⟩
  refine Entails.trans (by sep_perm) (sep_drop_pure (φ := _r_mr1 = ab 0 + 33#64) ?_)
  have hblk0_eq : sBs ++ rBs.take 31 = ids66.take 64 := by
    simp [ids66, List.take_append, hsBs33]
  have hblk0_64 : (ids66.take 64).length = 64 := by simp [hids66]
  have hm_blk0 : (ptsTo (ab 0) .full sBs ∗ ptsTo (ab 0 + 33#64) .full (rBs.take 31)) =
      ptsTo (ab 0) .full (ids66.take 64) := by
    rw [ptsTo_merge_at (ab 0) .full _ _ 33 hsBs33 (by simp [hrBs33]), hblk0_eq]
  refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hm_blk0)) ?_)
  conv_lhs => unfold ptsToU64
  have h96_1 : (leBytes64 1#64).length = 8 := AtomSep.Pure.leBytes64_length _
  prog_steps_block
  rw [evalAdd_decodeLE_leBytes64, show (1#64 : BitVec 64) + 1#64 = 2#64 by decide +kernel]
  prog_ext_call! (cmExt_sha256 F m (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33)
      (ab 0 + 64#64) (ab 0) .full inner0 1 (ids66.take 64)) => _r_c0
  · exact ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, by simpa using hblk0_64,
      h64_f.2.2 (by decide +kernel), h64_f.2.1, by rw [hblk0_64]; omega⟩
  have hblk0_s : ptsTo (ab 0) .full (ids66.take 64) =
      (ptsTo (ab 0) .full ((ids66.take 64).take 63) ∗ ptsTo (ab 0 + 63#64) .full ((ids66.take 64).drop 63)) := by
    conv_lhs => rw [← List.take_append_drop 63 (ids66.take 64)]
    rw [ptsTo_append (by simp [hblk0_64]), List.length_take_of_le (by omega)]
  have hblk0_d63 : ((ids66.take 64).drop 63).length = 1 := by simp [hblk0_64]
  rw [hblk0_s]
  prog_steps_block
  -- `b17` (`(2 >>> 6) == 0` -> `b19`) -> `b19`: store `2#8` at `ab 0 + 63`, `memcpy(ab 0, rPtr + 31, 2)` -> `b20`
  prog_enter
  prog_steps_block
  rw [show ((2#64 : BitVec 64) >>> 6 == 0#64) = true by decide +kernel]
  simp only [↓reduceIte]
  prog_enter
  have h63_0 : (Val.encodeLE MemW.w8 (Val.int W.w8 0#8)).length = 1 := by decide +kernel
  prog_steps_block
  have h63_s2 : ptsTo (ab 0) .full ((ids66.take 64).take 63) =
      (ptsTo (ab 0) .full (((ids66.take 64).take 63).take 2) ∗
       ptsTo (ab 0 + 2#64) .full (((ids66.take 64).take 63).drop 2)) := by
    conv_lhs => rw [← List.take_append_drop 2 ((ids66.take 64).take 63)]
    rw [ptsTo_append (by simp [hblk0_64]), List.length_take_of_le (by simp [hblk0_64])]
  rw [h63_s2]
  refine Entails.trans (by sep_perm) (lhs_bupd_call
    (ptsTo_demote_eq (ab 0) (((ids66.take 64).take 63).take 2) (n := (2#64 : BitVec 64).toNat)
      (by simp [hblk0_64])) ?_)
  prog_ext_call! (cmExt_memcpy F m .full (rBs.drop 31)) => _r_mr2
  · have hr31 : (rPtr + 31#64).toNat + 2 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add]; change (rPtr.toNat + 31) % 2 ^ 64 + 2 ≤ 2 ^ 64; omega
    simp only [show (2#64 : BitVec 64).toNat = 2 from rfl]
    exact ⟨by simp [hrBs33], by omega, hr31⟩
  have hr_re : (ptsTo rPtr .full (rBs.take 31) ∗ ptsTo (rPtr + 31#64) .full (rBs.drop 31)) =
      ptsTo rPtr .full rBs := hr_split.symm
  have hd64_eq : rBs.drop 31 = ids66.drop 64 := by
    simp only [ids66, List.drop_append, List.drop_eq_nil_of_le (by omega : sBs.length ≤ 64),
      List.nil_append, hsBs33]
  prog_enter
  refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hr_re)) ?_)
  rw [hd64_eq, show Val.encodeLE MemW.w8 (Val.int W.w8 2#8) = [2#8] by decide +kernel]
  rw [← AtomSep.sepConj_assoc R (PublicKeyAt receiverIkPtr dqR receiverIk.publicKey)]
  refine Entails.trans ?_
    (cm_msg_b20 F m tp ab sretPtr msgPtr rPtr dqMsg key ids66 b0 msg1 (((ids66.take 64).take 63).drop 2) rBs
      (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33)
      (R ∗ PublicKeyAt receiverIkPtr dqR receiverIk.publicKey)
      hab16 habBnd hids66 (by simp [hblk0_64]) hrBs33 hmsg1Nw hmsgLt hrPtrNe)
  unfold ptsToU64; sep_perm

set_option maxHeartbeats 400000 in
/-- `Natural/Bug25`: `bug25ComputeMacAtom` computes `computeMac` over
`msg.drop 1` for every non-empty `msg` (`1 ≤ msg.length`). -/
theorem bug25_compute_mac_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr : BitVec 64)
    (dqS dqR dqKey dqMsg : Dfrac)
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256)
    (msg : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded bug25ComputeMacAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug25ComputeMacAtom.id off = none)
    (hdealloc33 : ∀ ptr pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr 33 pa sa m.freeStackNeed))
    (hpkSer : ∀ pkPtr dqPk pk pa sa,
      AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
        (publicKeySerializeSpec m pkPtr dqPk pk pa sa))
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk
          st n bs))
    (hmemcpy : ∀ dq srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hhmacInit : ∀ pa sa outPtr keyPtr dqKey key,
      AbiCallOk onExit
        (pl.atomAddr
          rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCsaH01afIOROt_18libsignal_protocolAtomId)
        ctx (hmacNewFromSliceSpec F (m.Heap pa sa) outPtr keyPtr dqKey key)) :
    AbiCallOk onExit (pl.atomAddr bug25ComputeMacAtom.id) ctx
      (computeMacSpecOf (bug25ComputeMacFn F) (fun bs => 1 ≤ bs.length) m
        sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr dqS dqR dqKey dqMsg
        senderIk receiverIk macKey msg physAvail slotsAvail) := by
  let preFn : List (BitVec 64) → SepProp
    | [x0, x1, x2, x3, x4, x5, x6] =>
      ⌜x0 = sretPtr ∧ x1 = senderIkPtr ∧ x2 = receiverIkPtr ∧
        x3 = macKeyPtr ∧ x4 = 32#64 ∧
        x5 = msgPtr ∧ x6 = BitVec.ofNat 64 msg.length ∧
        sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ macKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧
        msgPtr.toNat + msg.length ≤ 2 ^ 64 ∧ msg.length < 2 ^ 58 ∧
        1 ≤ msg.length ∧
        2 * mallocPhysCost 33 ≤ physAvail ∧ 2 * mallocSlotsCost 33 ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 48 ∗
      IdentityKeyAt senderIkPtr dqS senderIk ∗
      IdentityKeyAt receiverIkPtr dqR receiverIk ∗
      ptsTo macKeyPtr dqKey (keyToBytes32 macKey) ∗
      ptsTo msgPtr dqMsg msg ∗
      m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
    IdentityKeyAt senderIkPtr dqS senderIk ∗
    IdentityKeyAt receiverIkPtr dqR receiverIk ∗
    ptsTo macKeyPtr dqKey (keyToBytes32 macKey) ∗
    ptsTo msgPtr dqMsg msg ∗
    ptsToU64 sretPtr .full resultOkNeg2Word ∗
    ptsTo (sretPtr + 8#64) .full (bug25ComputeMacFn F senderIk receiverIk macKey msg) ∗
    ptsToUninit (sretPtr + 16#64) 32 ∗
    m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail)
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 100) (ccId := 0) (nArgs := 7) (nRets := 1)
    (cm_prog_linked F m hcode hnoVen hdealloc33 hpkSer hsha256 hmemcpy hmemset hhmacInit)
    rfl (Nat.le_refl _) preFn postFn
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (fun xs hLen => ?_)
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hLen)
  dsimp only [preFn, postFn]
  prog_inline
  intro ab hab
  have hab16 : (ab 0).toNat % 16 = 0 := cm_ab0_mod16 hab
  refine Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_elim_right ctx _)) ?_
  conv_lhs =>
    rw [show midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cmFn.1.allocas ab =
          (⌜(ab 0).toNat + 400 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 400 ∗ AtomSep.emp) from allocaRes_singleton _ ab,
        AtomSep.sepConj_emp, AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun
    ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hsretNw, hkeyNw, hmsgNw, hmsgLt, hmsgPos, hpa, hsa⟩ => ?_
  conv_lhs =>
    rw [AtomSep.sepConj_comm _ (⌜(ab 0).toNat + 400 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 400), AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun habBnd => ?_
  subst x0 x1 x2 x3 x4 x5 x6
  obtain ⟨b0, msg1, rfl⟩ := List.exists_cons_of_ne_nil
    (show msg ≠ [] by intro h; rw [h] at hmsgPos; simp at hmsgPos)
  have hmsg1Nw : (msgPtr + 1#64).toNat + msg1.length ≤ 2 ^ 64 := by
    by_cases h0 : msg1.length = 0
    · rw [h0, Nat.add_zero]; exact Nat.le_of_lt (msgPtr + 1#64).isLt
    · simp only [List.length_cons] at hmsgNw; bv_omega
  have hmsgConsEq := ptsTo_cons_eq msgPtr dqMsg b0 msg1 (by simp at hmsgLt ⊢; omega)
  have h0_f := ab_off_facts hab16 habBnd 0 144 (by omega)
  have h144_f := ab_off_facts hab16 habBnd 144 152 (by omega)
  have hkeyLen : (keyToBytes32 macKey).length = 32 := by simp [keyToBytes32]
  -- `b0` (`32 == 32` -> `b1`)
  prog_enter
  prog_steps_block
  -- `b1`: split `ab 0` into `[144, 152, 104]` and call `hmac_new_from_slice`
  prog_enter
  prog_alloca_split (ab 0) into [144, 152, 104]
  prog_steps_block
  prog_ext_call! (cmExt_hmac F m physAvail slotsAvail (ab 0 + 144#64) macKeyPtr dqKey (keyToBytes32 macKey)) => _
  · exact ⟨rfl, rfl, by simp [hkeyLen], h144_f.2.2 (by decide +kernel), h144_f.2.1,
      by rw [hkeyLen]; exact hkeyNw, by omega⟩
  conv_lhs => unfold ptsToU64
  have htag_len : (leBytes64 0#64).length = 8 := AtomSep.Pure.leBytes64_length _
  prog_steps_block
  rw [show Val.decodeLE MemW.w64 (List.take 8 (List.drop 0 (leBytes64 0#64))) =
        Val.int W.w64 0#64 by decide +kernel]
  simp only [↓reduceDIte, show (0#64 == 1#64) = false by decide +kernel, Bool.false_eq_true, ↓reduceIte]
  -- `b2`: unpack `HmacSha256Own`, copy 144B from `ab 0 + 152` to `ab 0 + 0`, call `PublicKey::serialize(senderIk)`
  conv_lhs =>
    unfold HmacSha256Own HmacSha256At
    simp only [AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun pad0 => ?_
  conv_lhs =>
    rw [AtomSep.sepConj_comm (ptsTo (ab 0 + 144#64) .full (leBytes64 0#64))]
    simp only [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, _, hpad0⟩ => ?_
  simp only [List.length_nil, Nat.zero_mod, Nat.sub_zero] at hpad0
  set key := keyToBytes32 macKey
  set hm0Bs := hmacSha256Bytes F key [] pad0
  have hhm0_144 : hm0Bs.length = 144 := hmacSha256Bytes_length F key [] pad0 hpad0
  rw [show ab 0 + 144#64 + 8#64 = ab 0 + 152#64 by bv_omega,
      (merge_take16_9 (ab 0 + 152#64) hm0Bs hhm0_144).symm,
      show ab 0 + 152#64 + 16#64 = ab 0 + 168#64 by bv_omega,
      show ab 0 + 152#64 + 32#64 = ab 0 + 184#64 by bv_omega,
      show ab 0 + 152#64 + 48#64 = ab 0 + 200#64 by bv_omega,
      show ab 0 + 152#64 + 64#64 = ab 0 + 216#64 by bv_omega,
      show ab 0 + 152#64 + 80#64 = ab 0 + 232#64 by bv_omega,
      show ab 0 + 152#64 + 96#64 = ab 0 + 248#64 by bv_omega,
      show ab 0 + 152#64 + 112#64 = ab 0 + 264#64 by bv_omega,
      show ab 0 + 152#64 + 128#64 = ab 0 + 280#64 by bv_omega]
  have hh0 : (List.take 16 (List.drop 0 hm0Bs)).length = 16 := by simp [hhm0_144]
  have hh16 : (List.take 16 (List.drop 16 hm0Bs)).length = 16 := by simp [hhm0_144]
  have hh32 : (List.take 16 (List.drop 32 hm0Bs)).length = 16 := by simp [hhm0_144]
  have hh48 : (List.take 16 (List.drop 48 hm0Bs)).length = 16 := by simp [hhm0_144]
  have hh64 : (List.take 16 (List.drop 64 hm0Bs)).length = 16 := by simp [hhm0_144]
  have hh80 : (List.take 16 (List.drop 80 hm0Bs)).length = 16 := by simp [hhm0_144]
  have hh96 : (List.take 16 (List.drop 96 hm0Bs)).length = 16 := by simp [hhm0_144]
  have hh112 : (List.take 16 (List.drop 112 hm0Bs)).length = 16 := by simp [hhm0_144]
  have hh128 : (List.take 16 (List.drop 128 hm0Bs)).length = 16 := by simp [hhm0_144]
  prog_alloca_split (ab 0) into [16, 16, 16, 16, 16, 16, 16, 16, 16]
  prog_enter
  prog_steps_block
  simp only [MemW.bytes, List.drop_zero, List.take_take, Nat.min_self]
  rw [Val.encodeLE_decodeLE .w128 (by simp [hhm0_144, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [hhm0_144, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [hhm0_144, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [hhm0_144, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [hhm0_144, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [hhm0_144, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [hhm0_144, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [hhm0_144, MemW.bytes]),
      Val.encodeLE_decodeLE .w128 (by simp [hhm0_144, MemW.bytes])]
  have hm0_dst := merge_take16_9 (ab 0) hm0Bs hhm0_144
  have hm0_src := merge_take16_9 (ab 0 + 152#64) hm0Bs hhm0_144
  refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hm0_dst)) ?_)
  refine Entails.trans (by
    rw [show ab 0 + 168#64 = ab 0 + 152#64 + 16#64 by bv_omega,
        show ab 0 + 184#64 = ab 0 + 152#64 + 32#64 by bv_omega,
        show ab 0 + 200#64 = ab 0 + 152#64 + 48#64 by bv_omega,
        show ab 0 + 216#64 = ab 0 + 152#64 + 64#64 by bv_omega,
        show ab 0 + 232#64 = ab 0 + 152#64 + 80#64 by bv_omega,
        show ab 0 + 248#64 = ab 0 + 152#64 + 96#64 by bv_omega,
        show ab 0 + 264#64 = ab 0 + 152#64 + 112#64 by bv_omega,
        show ab 0 + 280#64 = ab 0 + 152#64 + 128#64 by bv_omega]
    sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq hm0_src)) ?_)
  unfold IdentityKeyAt
  prog_ext_call! (cmExt_pkSer F m senderIkPtr dqS senderIk.publicKey physAvail slotsAvail) => (sPtr, sLen)
  · exact ⟨rfl, by omega, by omega⟩
  set sBs := senderIk.publicKey.serialize
  have hsBs33 : sBs.length = 33 := by simp [sBs, PublicKey.serialize]
  rw [boxSliceRegsOwn_33 hsBs33, AtomSep.sepConj_comm (PublicKeyAt senderIkPtr dqS senderIk.publicKey)]
  simp only [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, hsPtrNe, hsNw, hsLen⟩ => ?_
  subst hsLen
  have hsp0 := split_hmacSha256Bytes_at F (ab 0) key [] pad0 hpad0
  dsimp only at hsp0
  simp only [List.length_nil, Nat.zero_mod, Nat.zero_div, Nat.mul_zero, List.drop_zero,
    List.take_zero, show chunks64 [] = [] from rfl, List.foldl_nil, Nat.add_zero] at hsp0
  rw [hsp0, show ab 0 + 0#64 = ab 0 by bv_omega,
      ptsTo_append (bs1 := pad0) (by simp [hpad0]), hpad0,
      AtomSep.ptsTo_nil, AtomSep.emp_sepConj]
  have h63_0 : ([0#8] : List (BitVec 8)).length = 1 := rfl
  prog_steps_block
  rw [show BitVec.zeroExtend 64 ([0#8] : List (BitVec 8))[0] = 0#64 from rfl,
      show (64#64 - 0#64 : BitVec 64).ule 33#64 = false by decide +kernel]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- `b3`: demote `[ab 0..33)` and `[ab 0 + 144..296)`, copy `sBs`, store `33#8` at `ab 0 + 63` -> `b11`
  prog_enter
  prog_steps_block
  have hpad0_s : ptsTo (ab 0) .full pad0 =
      (ptsTo (ab 0) .full (pad0.take 33) ∗ ptsTo (ab 0 + 33#64) .full (pad0.drop 33)) := by
    conv_lhs => rw [← List.take_append_drop 33 pad0]
    rw [ptsTo_append (by simp [hpad0]), List.length_take_of_le (by omega)]
  have hdem_b3 : (ptsTo (ab 0) .full (pad0.take 33) ∗
      ptsTo (ab 0 + 144#64) .full (leBytes64 0#64) ∗
      ptsTo (ab 0 + 152#64) .full hm0Bs ∗ ptsToUninit (ab 0 + 296#64) 104) ⊢
      |==> (ptsToUninit (ab 0) (33#64 : BitVec 64).toNat ∗ ptsToUninit (ab 0 + 144#64) 256) := by
    refine Entails.trans (AtomSep.sepConj_mono
      (ptsTo_demote_eq (ab 0) (pad0.take 33) (n := (33#64 : BitVec 64).toNat) (by simp [hpad0]))
      (Entails.trans (AtomSep.sepConj_mono (ptsTo_demote_eq (ab 0 + 144#64) (leBytes64 0#64) htag_len)
        (Entails.trans (AtomSep.sepConj_mono_left _ (ptsTo_demote_eq (ab 0 + 152#64) hm0Bs hhm0_144))
          (AtomSep.bupd_frame_r _ _)))
        (AtomSep.bupd_sepConj _ _))) ?_
    refine Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono (AtomSep.sepConj_mono_right _ (Entails.of_eq ?_)))
    rw [← sepConj_assoc, show ab 0 + 152#64 = ab 0 + 144#64 + 8#64 by bv_omega,
        AtomSep.ptsToUninit_merge_step (by decide +kernel) (base := ab 0 + 144#64) (m := 8) (n := 144),
        show ab 0 + 296#64 = ab 0 + 144#64 + 152#64 by bv_omega,
        AtomSep.ptsToUninit_merge_step (by decide +kernel) (base := ab 0 + 144#64) (m := 152) (n := 104)]
  rw [hpad0_s]
  refine Entails.trans (by sep_perm) (lhs_bupd_call hdem_b3 ?_)
  prog_ext_call! (cmExt_memcpy F m .full sBs) => _r_ms1
  · simp only [show (33#64 : BitVec 64).toNat = 33 from rfl]
    exact ⟨hsBs33, by omega, hsNw⟩
  refine Entails.trans (by sep_perm) (sep_drop_pure (φ := _r_ms1 = ab 0) ?_)
  prog_steps_block
  -- `b11`: deallocate `sPtr` -> `b12` (`cm_recv_b12`)
  prog_enter
  prog_steps_block
  refine Entails.trans (by sep_perm) (lhs_bupd_call (ptsTo_demote_eq sPtr sBs hsBs33) ?_)
  prog_ext_call! (cmExt_dealloc F m sPtr (physAvail - mallocPhysCost 33) (slotsAvail - mallocSlotsCost 33)) => _
  prog_enter
  rw [show Val.encodeLE MemW.w8 (Val.int W.w8 33#8) = [33#8] by decide +kernel, hmsgConsEq]
  have hmac_eq : bug25ComputeMacFn F senderIk receiverIk macKey (b0 :: msg1) =
      hmacSha256Trunc8 F key ((sBs ++ receiverIk.publicKey.serialize) ++ msg1) := rfl
  rw [hmac_eq]
  refine Entails.trans (by unfold IdentityKeyAt; sep_perm) (Entails.trans
    (cm_recv_b12 F m 0#64 ab sretPtr receiverIkPtr msgPtr dqR dqMsg receiverIk key sBs b0 msg1 (pad0.drop 33)
      (physAvail - mallocPhysCost 33 + freePhysRefund 33) (slotsAvail - mallocSlotsCost 33)
      (PublicKeyAt senderIkPtr dqS senderIk.publicKey ∗ ptsTo macKeyPtr dqKey key ∗ ptsToU8 msgPtr dqMsg b0)
      hab16 habBnd hsBs33 (by simp [hpad0]) hmsg1Nw hmsgLt (by omega) (by omega))
    (wpBlockTerm_mono_sep
      (fun rv => bupd_mono (AtomSep.sepConj_mono_right _ (by
        refine matchGprList_elim1 (Q := fun vs => matchGprList 1 vs _) fun _ => ?_
        dsimp only [matchGprList]
        rw [show (physAvail - mallocPhysCost 33 + freePhysRefund 33) - mallocPhysCost 33 + freePhysRefund 33 =
              computeMacPhysAfter physAvail from rfl,
            show (slotsAvail - mallocSlotsCost 33) - mallocSlotsCost 33 =
              computeMacSlotsAfter slotsAvail by unfold computeMacSlotsAfter; omega]
        unfold IdentityKeyAt; sep_perm)))
      (fun _ => AtomSep.pure_elim False.elim)))

end BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMac
