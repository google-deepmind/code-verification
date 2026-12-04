/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple

/-!
# Prologue Framing, `OptVersionNegotiationPB` Splitters, & Shared Cleanup (`Cli.SpqrSendPrologueBase`)

Shared `.rodata` extractors, `OptVersionNegotiationPBOwn` / `V1StatePBOwn` peek-and-split lemmas,
and `0x038c..0x039c -> 0x1204` cleanup helpers for `SpqrSendPrologue` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendPrologueBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  CodeAtomLoaded RODataAtomLoaded StackBelow regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  Reaches sepConj_assoc sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_elim
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsToUninit_add bupd_frame_r)
open Carbon.ObjLink (LinkPlacement ObjDataAtom)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem Error V1State ChainPB VersionNegotiationPB
  States spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith send)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own OptVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Generated.Cli (libsignal_cli_ratchet_cst16_off30Atom)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom spqrSendCoinsJtAtom
  CliSpqrSendPlacement CliSpqrSendLoadedCtx ro_alias_ratchet_cst16_off30 roDataAtomLoaded_ptsTo_bounds)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn SpqrOptByteVecOwn OptChainParamsPBOwn
  OptChainPBOwn VersionNegotiationPBOwn OptVersionNegotiationPBOwn SpqrErrorBytesMatch SpqrErrorOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (nicheMinus2Word nicheMinus3Word OptUnchunkedCt1SentPBOwn
  UnchunkedCt1SentPBOwn ChunkedCt1SampledPBOwn V1StatePBOwn SendResultOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad spqrSendTapeAfter)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (spqrSendNextPtrAfter CliSpqrSendBudgets CliSpqrSendExtDeps)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (Relocatable add_ofNat_bound relocatable_ptsToU32
  relocatable_optChainParamsPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (statesTagWord)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (SimdCalleeSaved simdCalleeSaved_of_call
  SavedCalleeRegsOwn SendDropChainAt1204)
open LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple (arm_simd_eq arm_mat arm_absorb ptsTo_split2 ptsTo_join2)

/-! ## 1. ROData, No-Refund Dealloc, & `SpqrErrorOwn` / `OptVersionNegotiationPBOwn` Helpers -/

theorem ctx_send_jt {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ RODataAtomLoaded spqrSendCoinsJtAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

theorem ctx_cst16_off30 {pl : LinkPlacement} {ctx : SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded libsignal_cli_ratchet_cst16_off30Atom pl :=
  Entails.trans (Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)) (ro_alias_ratchet_cst16_off30 hpl)

@[expose] def freeBlockNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb => ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa
  post := fun _ _ => heap pa sa

attribute [local irreducible] CliSpqrSendLoadedCtx
set_option maxRecDepth 100000

@[simp] theorem freeBlockNoRefundSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeBlockNoRefundSpec heap block ptr req pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem freeBlockNoRefundSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeBlockNoRefundSpec heap block ptr req pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dealloc_block_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    (m : MallocngIface onExit pl) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (ptr : BitVec 64) (req pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) :=
  AbiCallOk.conseq (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _))
    (deps.runtime.rust_dealloc_block_ok m ptr req pa sa hrt hm)

theorem reaches_with_roData {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (atom : ObjDataAtom) {pl : LinkPlacement} {ctx state : SepProp} [SepPersistent ctx]
    {post : BitVec 64 → SepProp} (hsplit : state ⊢ state ∗ ctx) (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hk : (pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 →
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48 →
      Reaches onExit pc (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) post)
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide) :
    Reaches onExit pc state post := by
  have hout := Entails.trans hro (roDataAtomLoaded_ptsTo_bounds hrel hlen)
  have hperm : (state ∗ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes)) =
    (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes)) := by sep_perm
  refine Reaches.mono_pre (Entails.trans hsplit (Entails.trans (sepConj_mono_right state hout) (Entails.of_eq hperm))) ?_
  exact Reaches.pure_left fun ⟨hal, h48⟩ => hk hal h48

theorem stackBelow_sp_bound (sp : BitVec 64) (cap : Nat) :
    StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
  unfold StackBelow; apply pure_sepConj_elim_left; intro h
  exact pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)

private theorem pull_pure_end4 (A B C D : SepProp) (φ : Prop) :
    (A ∗ B ∗ C ∗ D ∗ ⌜φ⌝) = (⌜φ⌝ ∗ A ∗ B ∗ C ∗ D) := by sep_perm

private theorem pull_pure_mid4 (A B C D : SepProp) (φ : Prop) (E : SepProp) :
    (A ∗ B ∗ C ∗ D ∗ ⌜φ⌝ ∗ E) = (⌜φ⌝ ∗ A ∗ B ∗ C ∗ D ∗ E) := by sep_perm

@[expose] def SpqrErrorRest (err : Error) (bs : List (BitVec 8)) : SepProp :=
  ⌜SpqrErrorBytesMatch bs err⌝ ∗
  match err with
  | .invalidParams msg =>
    ∃ₛ sPtr : BitVec 64,
      let msgBytes := msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat
      ⌜bs.extract 8 16 = leBytes64 sPtr ∧ bs.extract 16 24 = leBytes64 (BitVec.ofNat 64 msgBytes.length) ∧
        sPtr.toNat + msgBytes.length ≤ 2 ^ 64⌝ ∗ ptsTo sPtr .discarded msgBytes
  | _ => emp

theorem spqrErrorOwn_to_chunks (ptr : BitVec 64) (err : Error) :
    SpqrErrorOwn ptr .full err ⊢ ∃ₛ (c0 c1 : List (BitVec 8)), ⌜c0.length = 16 ∧ c1.length = 8⌝ ∗
      ptsTo ptr .full c0 ∗ ptsTo (ptr + 16#64) .full c1 ∗ SpqrErrorRest err (c0 ++ c1) := by
  unfold SpqrErrorOwn SpqrErrorRest; apply sepExists_elim; intro bs; apply pure_sepConj_elim_left; intro ⟨hbnd, hmatch⟩
  have h24 : bs.length = 24 := hmatch.1
  refine Entails.trans ?_ (sepExists_intro _ (bs.take 16)); refine Entails.trans ?_ (sepExists_intro _ (bs.drop 16))
  rw [List.take_append_drop 16 bs, ptsTo_split2 ptr bs 16 8 h24 hbnd]
  cases err <;> dsimp only <;> sep_cancel <;> exact ⟨by simp [h24], by simp [h24]⟩

theorem pack_err_sendResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (err : Error) (c0 c1 tail40 : List (BitVec 8))
    (hsret : sretPtr.toNat + 72 ≤ 2 ^ 64) (hc0 : c0.length = 16) (hc1 : c1.length = 8) (htail : tail40.length = 40) :
    (ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsTo (sretPtr + 8#64) .full c0 ∗
      ptsTo (sretPtr + 24#64) .full c1 ∗ ptsTo (sretPtr + 32#64) .full tail40 ∗ SpqrErrorRest err (c0 ++ c1)) ⊢
    SendResultOwn block sretPtr .full (.error (.err err)) := by
  have hb24 := add_ofNat_bound (ptr := sretPtr) (n1 := 8) (n2 := 24) (by omega)
  have herr : (ptsTo (sretPtr + 8#64) .full c0 ∗ ptsTo (sretPtr + 24#64) .full c1 ∗
      SpqrErrorRest err (c0 ++ c1)) ⊢ SpqrErrorOwn (sretPtr + 8#64) .full err := by
    unfold SpqrErrorRest
    have hp_err : ∀ (A B R : SepProp) (φ : Prop), (A ∗ B ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ R)) :=
      fun _ _ _ _ => by sep_perm
    rw [hp_err]
    apply pure_sepConj_elim_left; intro hmatch
    unfold SpqrErrorOwn; refine Entails.trans ?_ (sepExists_intro _ (c0 ++ c1))
    have hj := ptsTo_join2 (sretPtr + 8#64) c0 c1 16 8 hc0 hc1 hb24
    rw [show (sretPtr + 8#64) + 16#64 = sretPtr + 24#64 by bv_omega] at hj
    sep_rw [hj]; exact pure_sepConj_intro_left ⟨hb24, hmatch⟩ (by cases err <;> dsimp only <;> sep_perm)
  unfold SendResultOwn; dsimp only; refine Entails.trans ?_ (sepExists_intro _ tail40)
  refine pure_sepConj_intro_left ⟨hsret, htail⟩ ?_
  sep_rw [herr]; sep_perm

@[expose] def VnTail24Own (vn : VersionNegotiationPB) (p : BitVec 64) : SepProp :=
  ∃ₛ pad : List (BitVec 8), ⌜pad.length = 4⌝ ∗ OptChainParamsPBOwn p .full vn.chainParams ∗
    ptsToU32 (p + 12#64) .full vn.direction ∗ ptsToU32 (p + 16#64) .full vn.minVersion ∗ ptsTo (p + 20#64) .full pad

private theorem relocatable_vnTail24Own (vn : VersionNegotiationPB) : Relocatable 24 (VnTail24Own vn) := by
  refine Relocatable.sepExists fun pad => Relocatable.pure_left (pad.length = 4) fun hpad => ?_
  refine Relocatable.congr (fun p _ => ⟨by simp only [BitVec.add_assoc]; dsimp; sep_perm,
    by simp only [BitVec.add_assoc]; dsimp; sep_perm⟩)
    ((relocatable_optChainParamsPBOwn vn.chainParams).seq ((relocatable_ptsToU32 vn.direction).seq
      ((relocatable_ptsToU32 vn.minVersion).seq (SpqrSendReloc.relocatable_ptsTo pad hpad))))

@[expose] def OptVnRest (block : BitVec 64 → Nat → SepProp)
    (opt : Option VersionNegotiationPB) (w0 : BitVec 64) (v0 v1 v2 : List (BitVec 8)) : SepProp :=
  match opt with
  | none => ⌜w0 = vecNoneNicheWord⌝
  | some vn =>
    ∃ₛ (cap : Nat) (bufPtr : BitVec 64) (H24 : SepProp),
      ⌜w0 = BitVec.ofNat 64 cap ∧ v0 = leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 vn.authKey.length) ∧
        vn.authKey.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧
        (∀ dst24 : BitVec 64, dst24.toNat + 24 ≤ 2 ^ 64 → (ptsTo dst24 .full (v1 ++ v2) ∗ H24) ⊢ VnTail24Own vn dst24)⌝ ∗
      H24 ∗ (if cap = 0 then emp else ptsTo bufPtr .full vn.authKey ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗ block bufPtr cap)

theorem optVnOwn_to_split (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option VersionNegotiationPB) (hbnd : ptr.toNat + 0x30 ≤ 2 ^ 64) :
    OptVersionNegotiationPBOwn block ptr .full opt ⊢ ∃ₛ (w0 : BitVec 64) (v0 v1 v2 : List (BitVec 8)),
      ⌜w0 ≠ nicheMinus2Word ∧ v0.length = 16 ∧ v1.length = 8 ∧ v2.length = 16⌝ ∗
      ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full v0 ∗ ptsTo (ptr + 24#64) .full v1 ∗
      ptsTo (ptr + 32#64) .full v2 ∗ OptVnRest block opt w0 v0 v1 v2 := by
  cases opt with
  | none =>
    unfold OptVersionNegotiationPBOwn OptVnRest; dsimp only
    apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro ⟨_, hlen⟩
    have hs1 := ptsTo_split2 (ptr + 8#64) tail 16 24 hlen (add_ofNat_bound (n1 := 8) (n2 := 40) hbnd)
    have hs2 := ptsTo_split2 (ptr + 24#64) (tail.drop 16) 8 16 (by simp [hlen]) (add_ofNat_bound (n1 := 24) (n2 := 24) hbnd)
    rw [show (ptr + 8#64) + 16#64 = ptr + 24#64 by bv_omega] at hs1
    rw [show (ptr + 24#64) + 8#64 = ptr + 32#64 by bv_omega] at hs2
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord); refine Entails.trans ?_ (sepExists_intro _ (tail.take 16))
    refine Entails.trans ?_ (sepExists_intro _ ((tail.drop 16).take 8)); refine Entails.trans ?_ (sepExists_intro _ ((tail.drop 16).drop 8))
    rw [hs1, hs2]; sep_cancel; exact ⟨by decide, by simp [hlen], by simp [hlen], by simp [hlen]⟩
  | some vn =>
    unfold OptVersionNegotiationPBOwn VersionNegotiationPBOwn SpqrByteVecOwn RustVecU8Own
    dsimp only; simp only [↓reduceIte]; apply sepExists_elim; intro pad; apply pure_sepConj_elim_left; intro ⟨_, hpad⟩
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap; rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
    rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro ⟨_, hle, hcap63, hne, hbuf⟩
    have htail_in : (OptChainParamsPBOwn (ptr + 0x18#64) .full vn.chainParams ∗
        ptsToU32 (ptr + 0x24#64) .full vn.direction ∗ ptsToU32 (ptr + 0x28#64) .full vn.minVersion ∗
        ptsTo (ptr + 0x2c#64) .full pad) ⊢ VnTail24Own vn (ptr + 0x18#64) := by
      unfold VnTail24Own; refine Entails.trans ?_ (sepExists_intro _ pad)
      rw [show (ptr + 0x18#64) + 12#64 = ptr + 0x24#64 by bv_omega,
        show (ptr + 0x18#64) + 16#64 = ptr + 0x28#64 by bv_omega,
        show (ptr + 0x18#64) + 20#64 = ptr + 0x2c#64 by bv_omega]
      exact pure_sepConj_intro_left hpad Entails.rfl
    have hrel24 := Entails.trans htail_in (relocatable_vnTail24Own vn (ptr + 0x18#64) (add_ofNat_bound (n1 := 0x18) (n2 := 24) hbnd))
    sep_rw [hrel24]; simp only [sepExists_sepConj_left, sepConj_assoc]
    apply sepExists_elim; intro bs24; apply sepExists_elim; intro H24; apply pure_sepConj_elim_left; intro ⟨hbs24, hrec24⟩
    let v0 := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 vn.authKey.length)
    have hv0_eq := ptsTo_join2 (ptr + 8#64) (leBytes64 bufPtr) (leBytes64 (BitVec.ofNat 64 vn.authKey.length))
      8 8 rfl rfl (add_ofNat_bound (n1 := 8) (n2 := 16) (by omega))
    rw [show (ptr + 8#64) + 8#64 = ptr + 16#64 by bv_omega] at hv0_eq
    have hbs24_split := ptsTo_split2 (ptr + 24#64) bs24 8 16 hbs24 (add_ofNat_bound (n1 := 24) (n2 := 24) hbnd)
    rw [show (ptr + 24#64) + 8#64 = ptr + 32#64 by bv_omega] at hbs24_split
    have hw0_ne : BitVec.ofNat 64 cap ≠ nicheMinus2Word := by
      intro heq; have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at ht
      have : nicheMinus2Word.toNat = 2 ^ 64 - 2 := by decide
      omega
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap)); refine Entails.trans ?_ (sepExists_intro _ v0)
    refine Entails.trans ?_ (sepExists_intro _ (bs24.take 8)); refine Entails.trans ?_ (sepExists_intro _ (bs24.drop 8))
    unfold OptVnRest; dsimp only; simp only [sepExists_sepConj_right]
    refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ H24); sep_rw [hv0_eq, hbs24_split]; sep_cancel
    · exact ⟨hw0_ne, rfl, by simp [hbs24], by simp [hbs24]⟩
    · refine ⟨rfl, rfl, hle, hcap63, hne, hbuf, fun dst24 hdst24 => ?_⟩
      rw [List.take_append_drop]; exact hrec24 dst24 hdst24

theorem optVnOwn_of_split (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (opt : Option VersionNegotiationPB) (w0 : BitVec 64) (v0 v1 v2 : List (BitVec 8))
    (hdst : dst.toNat + 0x30 ≤ 2 ^ 64) (hv0 : v0.length = 16) (hv1 : v1.length = 8) (hv2 : v2.length = 16) :
    (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full v0 ∗ ptsTo (dst + 24#64) .full v1 ∗
      ptsTo (dst + 32#64) .full v2 ∗ OptVnRest block opt w0 v0 v1 v2) ⊢ OptVersionNegotiationPBOwn block dst .full opt := by
  have hj12 := ptsTo_join2 (dst + 24#64) v1 v2 8 16 hv1 hv2 (add_ofNat_bound (n1 := 24) (n2 := 24) hdst)
  rw [show (dst + 24#64) + 8#64 = dst + 32#64 by bv_omega] at hj12
  cases opt with
  | none =>
    unfold OptVersionNegotiationPBOwn OptVnRest; dsimp only; rw [pull_pure_end4]; apply pure_sepConj_elim_left; rintro rfl
    have hj0 := ptsTo_join2 (dst + 8#64) v0 (v1 ++ v2) 16 24 hv0 (by simp [hv1, hv2]) (add_ofNat_bound (n1 := 8) (n2 := 40) hdst)
    rw [show (dst + 8#64) + 16#64 = dst + 24#64 by bv_omega] at hj0
    refine Entails.trans ?_ (sepExists_intro _ (v0 ++ (v1 ++ v2))); sep_rw [hj12, hj0]; sep_cancel
    exact ⟨hdst, by simp [hv0, hv1, hv2]⟩
  | some vn =>
    unfold OptVersionNegotiationPBOwn VersionNegotiationPBOwn SpqrByteVecOwn RustVecU8Own OptVnRest
    dsimp only; simp only [↓reduceIte, sepExists_sepConj_right]
    apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr; apply sepExists_elim; intro H24
    rw [pull_pure_mid4]; apply pure_sepConj_elim_left; rintro ⟨rfl, rfl, hle, hcap63, hne, hbuf, hrec24⟩
    have hv0_eq := (ptsTo_join2 (dst + 8#64) (leBytes64 bufPtr) (leBytes64 (BitVec.ofNat 64 vn.authKey.length))
      8 8 rfl rfl (add_ofNat_bound (n1 := 8) (n2 := 16) (by omega))).symm
    rw [show (dst + 8#64) + 8#64 = dst + 16#64 by bv_omega] at hv0_eq
    have htail_out := hrec24 (dst + 0x18#64) (add_ofNat_bound (n1 := 0x18) (n2 := 24) hdst)
    sep_rw [hv0_eq, hj12, htail_out]; unfold VnTail24Own; simp only [sepExists_sepConj_left, sepConj_assoc]
    apply sepExists_elim; intro pad; apply pure_sepConj_elim_left; intro hpad
    rw [show (dst + 0x18#64) + 12#64 = dst + 0x24#64 by bv_omega,
      show (dst + 0x18#64) + 16#64 = dst + 0x28#64 by bv_omega,
      show (dst + 0x18#64) + 20#64 = dst + 0x2c#64 by bv_omega]
    refine Entails.trans ?_ (sepExists_intro _ pad); refine pure_sepConj_intro_left ⟨hdst, hpad⟩ ?_
    refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    sep_cancel; exact ⟨by omega, hle, hcap63, hne, hbuf⟩

private theorem ofNat64_slt_one_iff {cap : Nat} (hcap63 : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap).slt 1#64 = true ↔ cap = 0 := by
  have hlt64 : cap < 2 ^ 64 := by omega
  have hmsb : (BitVec.ofNat 64 cap).msb = false := by
    rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact decide_eq_false (by omega)
  have htoInt : (BitVec.ofNat 64 cap).toInt = (cap : Int) := by
    rw [BitVec.toInt_eq_msb_cond]; simp only [hmsb, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have h1 : (1#64 : BitVec 64).toInt = 1 := by decide
  simp only [BitVec.slt, htoInt, h1, decide_eq_true_eq]; omega

theorem optVnRest_drop_of_slt (block : BitVec 64 → Nat → SepProp)
    (opt : Option VersionNegotiationPB) (w0 : BitVec 64) (v0 v1 v2 : List (BitVec 8))
    (hslt : w0.slt 1#64 = true) : OptVnRest block opt w0 v0 v1 v2 ⊢ emp := by
  cases opt with
  | none => unfold OptVnRest; dsimp only; sep_cancel
  | some vn =>
    unfold OptVnRest; dsimp only; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
    apply sepExists_elim; intro H24; apply pure_sepConj_elim_left; rintro ⟨rfl, _, _, hcap63, _, _, _⟩
    have hc0 := (ofNat64_slt_one_iff hcap63).mp hslt; subst hc0; simp only [↓reduceIte]; sep_cancel

theorem optVnRest_dealloc_of_not_slt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (opt : Option VersionNegotiationPB) (w0 : BitVec 64)
    (v0 v1 v2 : List (BitVec 8)) (hge : w0.slt 1#64 = false) :
    OptVnRest m.Block opt w0 v0 v1 v2 ⊢ ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
      ⌜1 ≤ cap ∧ cap < 2 ^ 63 ∧ w0 = BitVec.ofNat 64 cap ∧ bufPtr ≠ 0#64 ∧ word64OfBytesLE v0 0 = bufPtr⌝ ∗
      (|==> (ptsToUninit bufPtr cap ∗ m.Block bufPtr cap)) := by
  cases opt with
  | none =>
    unfold OptVnRest; dsimp only; refine Entails.trans (by rw [← Carbon.sepConj_emp ⌜_⌝]; exact Entails.rfl) ?_
    apply pure_sepConj_elim_left; rintro rfl
    have hfalse : vecNoneNicheWord.slt 1#64 = true := by decide
    rw [hfalse] at hge; cases hge
  | some vn =>
    unfold OptVnRest; dsimp only; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
    apply sepExists_elim; intro H24; apply pure_sepConj_elim_left; rintro ⟨rfl, rfl, hle, hcap63, hne, _⟩
    have hc_ne0 : cap ≠ 0 := by
      intro hc0; subst hc0; have hfalse : (0#64 : BitVec 64).slt 1#64 = true := by decide
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, hfalse] at hge; cases hge
    simp only [hc_ne0, ↓reduceIte]
    have hrec : (ptsTo bufPtr .full vn.authKey ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
        m.Block bufPtr cap) ⊢ |==> (ptsToUninit bufPtr cap ∗ m.Block bufPtr cap) := by
      simpa [sepConj_assoc] using m.reclaim_vec_prefix (ptr := bufPtr) (bs := vn.authKey) (req := cap) hle (by omega)
    have hw := Carbon.word64OfBytesLE_append_leBytes64_zero bufPtr (leBytes64 (BitVec.ofNat 64 vn.authKey.length))
    refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left ⟨by omega, hcap63, rfl, hne, hw⟩ ?_
    exact Entails.trans (by sep_cancel : (H24 ∗ _) ⊢ _) hrec

private theorem peek_u64_intro {P R : SepProp} {ptr w0 : BitVec 64}
    (hne : w0 ≠ nicheMinus3Word) (hback : (ptsToU64 ptr .full w0 ∗ R) ⊢ P) :
    (ptsToU64 ptr .full w0 ∗ R) ⊢ ∃ₛ (w : BitVec 64) (R' : SepProp),
      ⌜w ≠ nicheMinus3Word ∧ ((ptsToU64 ptr .full w ∗ R') ⊢ P)⌝ ∗ ptsToU64 ptr .full w ∗ R' := by
  refine Entails.trans ?_ (sepExists_intro _ w0)
  refine Entails.trans ?_ (sepExists_intro _ R)
  exact pure_sepConj_intro_left ⟨hne, hback⟩ Entails.rfl

private theorem v1_tag_peek {ptr tag : BitVec 64} {tlen : Nat} {Body : SepProp}
    (htag : tag ≠ nicheMinus3Word) (toff : BitVec 64) :
    (∃ₛ tail : List (BitVec 8), ⌜ptr.toNat + 224 ≤ 2 ^ 64 ∧ tail.length = tlen⌝ ∗
      ptsToU64 ptr .full tag ∗ Body ∗ ptsTo toff .full tail) ⊢
    ∃ₛ (w0 : BitVec 64) (R : SepProp),
      ⌜w0 ≠ nicheMinus3Word ∧ ((ptsToU64 ptr .full w0 ∗ R) ⊢
        ∃ₛ tail : List (BitVec 8), ⌜ptr.toNat + 224 ≤ 2 ^ 64 ∧ tail.length = tlen⌝ ∗
          ptsToU64 ptr .full tag ∗ Body ∗ ptsTo toff .full tail)⌝ ∗ ptsToU64 ptr .full w0 ∗ R := by
  apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
  refine peek_u64_intro htag ?_
  refine Entails.trans ?_ (sepExists_intro _ tail)
  exact pure_sepConj_intro_left hp Entails.rfl

theorem v1StatePBOwn_peek_head (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pb : V1State) :
    V1StatePBOwn block ptr .full pb ⊢ ∃ₛ (w0 : BitVec 64) (R : SepProp),
      ⌜w0 ≠ nicheMinus3Word ∧ ((ptsToU64 ptr .full w0 ∗ R) ⊢ V1StatePBOwn block ptr .full pb)⌝ ∗
      ptsToU64 ptr .full w0 ∗ R := by
  unfold V1StatePBOwn
  cases pb.innerState with
  | none =>
    dsimp only; apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
    refine peek_u64_intro (by decide) ?_
    refine Entails.trans ?_ (sepExists_intro _ tail)
    exact pure_sepConj_intro_left hp Entails.rfl
  | some inner =>
    cases inner with
    | keysUnsampled _ | keysSampled _ | headerSent _ | ct1Received _ | ekSentCt1Received _
    | noHeaderReceived _ | headerReceived _ | ekReceivedCt1Sampled _ | ct1Acknowledged _ | ct2Sampled _ =>
      exact v1_tag_peek (by decide) _
    | ct1Sampled v =>
      dsimp only [ChunkedCt1SampledPBOwn, OptUnchunkedCt1SentPBOwn]
      cases v.uc with
      | none =>
        dsimp only; apply pure_sepConj_elim_left; intro h224; simp only [sepExists_sepConj_left, sepConj_assoc]
        apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro huc
        refine peek_u64_intro (by decide) ?_
        refine pure_sepConj_intro_left h224 ?_
        refine Entails.trans ?_ (sepExists_intro _ tail)
        exact pure_sepConj_intro_left huc (by sep_perm)
      | some u =>
        dsimp only [UnchunkedCt1SentPBOwn]
        rw [show SpqrByteVecOwn block ptr .full u.hdr = RustVecU8Own block ptr .full u.hdr from rfl]
        unfold RustVecU8Own; simp only [↓reduceIte, sepExists_sepConj_right, sepExists_sepConj_left, sepConj_assoc]
        apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
        apply pure_sepConj_elim_left; intro h224; apply pure_sepConj_elim_left; intro h128
        apply pure_sepConj_elim_left; intro ⟨h24, hle, hcap63, hne, hbuf⟩
        have hw_ne : BitVec.ofNat 64 cap ≠ nicheMinus3Word := by
          intro heq; have ht := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at ht
          have : nicheMinus3Word.toNat = 2 ^ 64 - 3 := by decide
          omega
        refine peek_u64_intro hw_ne ?_
        refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
        exact pure_sepConj_intro_left h224 (pure_sepConj_intro_left h128 (by sep_cancel))

/-! ## 2. Tag Guard Arithmetic, Callee-Save Packing, & `0x038c..0x039c -> 0x1204` Cleanup -/

theorem statesTagWord_ne_minus1 {F : ShaCompress}
    (st : States spqrPolyApi (spqrAuthApi F)) : statesTagWord st ≠ vecNoneNicheWord := by
  cases st with
  | ct1Sampled s => rcases s with ⟨_, ⟨_, _ | _⟩, _⟩ <;> simp only [statesTagWord] <;> decide
  | _ => simp only [statesTagWord]; decide

theorem cmn2_bne_of_ne {x : BitVec 64} (hne : x ≠ nicheMinus2Word) : ((x + 2#64) != 0#64) = true := by
  rw [bne_iff_ne]; intro heq; apply hne; unfold nicheMinus2Word; bv_omega

theorem cmn3_bne_of_ne {x : BitVec 64} (hne : x ≠ nicheMinus3Word) : ((x + 3#64) != 0#64) = true := by
  rw [bne_iff_ne]; intro heq; apply hne; unfold nicheMinus3Word; bv_omega

theorem cmn1_beq_false_of_ne {x : BitVec 64} (hne : x ≠ vecNoneNicheWord) : ((x + 1#64) == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; intro heq; apply hne; unfold vecNoneNicheWord; bv_omega

theorem sle_one_eq_not_slt_one (x : BitVec 64) : (1#64 : BitVec 64).sle x = !x.slt 1#64 := by
  have h1 : (1#64 : BitVec 64).toInt = 1 := rfl
  simp only [BitVec.sle, BitVec.slt, h1]
  by_cases h : x.toInt < 1
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

private theorem ptsTo_stp_pair (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) = (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
  rwa [show (leBytes64 a).length = 8 from rfl] at h

theorem pack_savedCalleeRegs (sp1 : BitVec 64) (rb0 : MachineRegs) :
    (ptsTo sp1 .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (sp1 + 16#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
      ptsTo (sp1 + 32#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
      ptsTo (sp1 + 48#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
      ptsTo (sp1 + 64#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
      ptsTo (sp1 + 80#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢ SavedCalleeRegsOwn sp1 rb0 := by
  unfold SavedCalleeRegsOwn; repeat sep_rw [ptsTo_stp_pair]
  simp only [BitVec.add_assoc]; sep_perm

private theorem empty_spqrByteVecOwn (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hp : p.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
      SpqrByteVecOwn block p .full [] := by
  unfold SpqrByteVecOwn RustVecU8Own; refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64); simp only [↓reduceIte, List.length_nil]
  sep_cancel; exact ⟨hp, Nat.zero_le _, by decide, by decide, by decide⟩

theorem pack_empty_sendResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (tail16 : List (BitVec 8))
    (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64) (htail16 : tail16.length = 16) :
    (ptsTo sretPtr .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
      ptsTo (sretPtr + 0x10#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsToU64 (sretPtr + 0x20#64) .full 1#64 ∗
      ptsTo (sretPtr + 0x28#64) .full (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗
      ptsTo (sretPtr + 0x38#64) .full tail16) ⊢
    SendResultOwn block sretPtr .full (.ok { state := [], msg := [], key := none }) := by
  have hv1 := empty_spqrByteVecOwn block sretPtr (by omega)
  have hv2 := empty_spqrByteVecOwn block (sretPtr + 0x18#64) (add_ofNat_bound (n1 := 0x18) (n2 := 24) (by omega))
  rw [show (sretPtr + 0x18#64) + 8#64 = sretPtr + 0x20#64 by bv_omega,
    show (sretPtr + 0x18#64) + 16#64 = sretPtr + 0x28#64 by bv_omega] at hv2
  have hv3 : (ptsToU64 (sretPtr + 0x30#64) .full vecNoneNicheWord ∗ ptsTo (sretPtr + 0x38#64) .full tail16) ⊢
      SpqrOptByteVecOwn block (sretPtr + 0x30#64) .full none := by
    unfold SpqrOptByteVecOwn OptVecU8Own; dsimp only; refine Entails.trans ?_ (sepExists_intro _ tail16)
    rw [show (sretPtr + 0x30#64) + 8#64 = sretPtr + 0x38#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨add_ofNat_bound (n1 := 0x30) (n2 := 24) hsret_bnd, htail16⟩ Entails.rfl
  unfold SendResultOwn; dsimp only; repeat sep_rw [ptsTo_stp_pair]
  simp only [BitVec.add_assoc]; sep_rw [hv1, hv2, hv3]; exact pure_sepConj_intro_left hsret_bnd (by sep_cancel)

theorem with_sret_err_slots {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (sretPtr : BitVec 64) {post : BitVec 64 → SepProp}
    (hpull : P ⊢ ptsToUninit sretPtr 72 ∗ R := by sep_frame; exact Entails.rfl)
    (hk : ∀ r0 r1 r2 r3 : List (BitVec 8), r3.length = 40 →
      Reaches onExit pc (ptsTo sretPtr .full r0 ∗ ptsTo (sretPtr + 8#64) .full r1 ∗
        ptsTo (sretPtr + 24#64) .full r2 ∗ ptsTo (sretPtr + 32#64) .full r3 ∗ R) post) :
    Reaches onExit pc P post := by
  have hsplit : ptsToUninit sretPtr 72 = (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16 ∗
      ptsToUninit (sretPtr + 24#64) 8 ∗ ptsToUninit (sretPtr + 32#64) 40) := by
    rw [ptsToUninit_add (m := 32) (n := 40) (by decide), ptsToUninit_add (m := 24) (n := 8) (by decide),
      ptsToUninit_add (m := 8) (n := 16) (by decide)]; simp only [sepConj_assoc]
  refine Reaches.mono_pre (Entails.trans hpull (by rw [hsplit]; exact Entails.rfl)) ?_
  refine arm_mat sretPtr 8 (hk := fun r0 _ => ?_); refine arm_mat (sretPtr + 8#64) 16 (hk := fun r1 _ => ?_)
  refine arm_mat (sretPtr + 24#64) 8 (hk := fun r2 _ => ?_); refine arm_mat (sretPtr + 32#64) 40 (hk := fun r3 hr3 => ?_)
  exact Reaches.mono_pre (by sep_perm) (hk r0 r1 r2 r3 hr3)

theorem finish_vn_to_1204 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac}
    {stateBs tape : List (BitVec 8)} {physAvail slotsAvail physNeed slotsNeed calleeStack : Nat}
    (hpl : CliSpqrSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) {pa sa : Nat} {rb0 rb : MachineRegs}
    {optVn : Option VersionNegotiationPB} {optChain : Option ChainPB}
    {w0 : BitVec 64} {v0 v1 v2 : List (BitVec 8)} (b : Bool) {post : BitVec 64 → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x1f80#64) (hrb_x23 : rb.x23 = w0) (hsimd : SimdCalleeSaved rb0 rb)
    (hslt : w0.slt 1#64 = b) (hv0 : v0.length = 16) (hv1 : v1.length = 8) (hv2 : v2.length = 16)
    (hfree_st : m.freeStackNeed ≤ calleeStack) (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hcont : ∀ rb', Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1204#64)
      (ctx ∗ SendDropChainAt1204 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rb' optChain) post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + if b then 0x1204#64 else 0x038c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x30 ∗
        ptsToU64 (sp + 0x30#64) .full w0 ∗ ptsTo (sp + 0x38#64) .full v0 ∗
        ptsTo (sp + 0x48#64) .full v1 ∗ ptsTo (sp + 0x50#64) .full v2 ∗
        OptVnRest m.Block optVn w0 v0 v1 v2 ∗ OptChainPBOwn m.Block (sp + 0x60#64) .full optChain ∗
        ptsToUninit (sp + 0xb0#64) (0x1f20 - 0xb0) ∗ SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
        SendResultOwn m.Block sretPtr .full (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
          (spqrSendTapeAfter F K stateBs tape) ∗ m.Heap pa sa) post := by
  intro sp
  cases b with
  | true =>
    refine Reaches.mono_pre (by sep_rw [optVnRest_drop_of_slt m.Block optVn w0 v0 v1 v2 hslt]; exact Entails.rfl) ?_
    refine arm_absorb sp (sp + 0x30#64) 48 8 rfl ?_; refine arm_absorb sp (sp + 0x38#64) 56 16 hv0 ?_
    refine arm_absorb sp (sp + 0x48#64) 72 8 hv1 ?_; refine arm_absorb sp (sp + 0x50#64) 80 16 hv2 ?_
    refine Reaches.mono_pre ?_ (hcont rb)
    unfold SendDropChainAt1204; dsimp only; simp only [sepExists_sepConj_right]
    refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
    sep_cancel; exact ⟨hrb_sp, hsp0, hsp_bnd, hsimd, hpa, hsa⟩
  | false =>
    have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
    have hrb_eq : rb = { rb with sp := sp, x23 := w0 } := by cases rb; simp_all only [sp]
    rw [hrb_eq]; have hven398 := hpl.no_veneers spqrSendCoinsAtom.id 0x398
    refine Reaches.mono_pre (by
      sep_rw [optVnRest_dealloc_of_not_slt m optVn w0 v0 v1 v2 hslt]; simp only [sepExists_sepConj_left]; exact Entails.rfl) ?_
    apply Reaches.exists_left; intro cap; apply Reaches.exists_left; intro bufPtr
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜1 ≤ cap ∧ cap < 2 ^ 63 ∧ w0 = BitVec.ofNat 64 cap ∧ bufPtr ≠ 0#64 ∧ word64OfBytesLE v0 0 = bufPtr⌝ ∗ _) ?_
    apply Reaches.pure_left; rintro ⟨_, _, rfl, hne, hv0_w⟩
    refine Reaches.bupd_left
      (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (|==> (ptsToUninit bufPtr cap ∗ m.Block bufPtr cap)) ∗ _)
        (bupd_frame_r _ _)) ?_
    have hv0_split : ptsTo (sp + 0x38#64) .full v0 =
        (ptsToU64 (sp + 0x38#64) .full bufPtr ∗ ptsTo (sp + 0x40#64) .full (v0.drop 8)) := by
      have h := SpqrSendReloc.ptsTo_split_8 (sp + 0x38#64) .full v0 (by omega) (by omega)
      rwa [hv0_w, show (sp + 0x38#64) + 8#64 = sp + 0x40#64 by bv_omega] at h
    refine Reaches.mono_pre (by sep_rw [hv0_split]; exact Entails.rfl) ?_
    sym_steps to 0x398
    sym_call (dealloc_block_no_refund_ok m deps hrt_ctx hm_ctx bufPtr cap pa sa)
    have hsimd_call : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (arm_simd_eq hsimd) hcs
    sym_steps to 0x1204; sym_bind_regs rbAfter
    refine arm_absorb sp (sp + 0x30#64) 48 8 rfl ?_; refine arm_absorb sp (sp + 0x38#64) 56 8 rfl ?_
    refine arm_absorb (bs := v0.drop 8) sp (sp + 0x40#64) 64 8 (by simp [hv0]) ?_; refine arm_absorb sp (sp + 0x48#64) 72 8 hv1 ?_
    refine arm_absorb sp (sp + 0x50#64) 80 16 hv2 ?_; refine Reaches.mono_pre ?_ (hcont rbAfter)
    unfold SendDropChainAt1204; dsimp only; simp only [sepExists_sepConj_right]
    refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
    sep_cancel; exact ⟨rfl, hsp0, hsp_bnd, by dsimp [rbAfter]; exact arm_simd_eq hsimd_call, hpa, hsa⟩

end LibsignalBinary.Proofs.Cli.SpqrSendPrologueBase
