/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRun1a -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.Utf8Step
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.MainRunReloc
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRun1b
import LibsignalBinary.Proofs.Cli.MainRunEpilogue

/-!
# `libsignal_cli::run` Entry, `me.txt` Resolution, & `Call` Tag Dispatch (`Cli.MainRun1`)

ProofLib V5 symbolic-execution proofs for the entry prologue (`B0..B7`, `B19..B21`, `B50..B51`)
and `Call` tag dispatch (`B22`, `B23`, `B35`) of `libsignal_cli::run`, shared by both `MainRun`
(`Call::{Init,Send,Recv}` over `MallocngIface`) and `MainRunKeygenTop` (`Call::Keygen` over
`DeserHeap0`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRun1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add fsTreeOwn
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc emp_sepConj
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_mono bupd_intro
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom RODataAtomLoaded roDataAtomLoaded_noRelocs roDataAtomLoaded_bounds)
open ProofLib.V4 (AllocaId Val wpOps)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open LibsignalBinary.Proofs.Runtime.Defs (Utf8ErrorInfo utf8Validate fromUtf8Spec FromUtf8ResultOwn openatCap)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Utf8Step (from_utf8_sym_ok)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.LinkBase (
  CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_storesDrop
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainDataCtxPart1 CliMainDataCtxPart2)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  ResultNeg2AnyErrOwn RustVecU8Own SignalProtocolErrorAnyOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress CliAddressOwn CliOptAddressOwn DirEntrySliceOwn DirOwn StoresState StoresOwn
  CliCallVal CliCallOwn CliRunResultOwn
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (
  optAllocPhysCost optAllocSlotsCost
)
open LibsignalBinary.Proofs.Cli.StoresDefs (DIR_GET_PHYS DIR_GET_SLOTS dirGetOpt dirGetSpec)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropPlacement CliStoresDropLoadedCtx ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  addressFileBytes resolveOwnAddress? cliRunEval cliAddressAllocLen cliAddressSpec
  CliMainRunLeafDeps VecU8Tail rustVecU8Own_open_slice
  optAllocPhysCost_le_bound optAllocSlotsCost_le_32
)
open LibsignalBinary.Proofs.Cli.MainRunReloc (
  speAnyOwn_detach6 SpeDetached SpeDetached6 speAnyOwn_reattach6
)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (
  pers_pair extract_malformed_words
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (
  RawHeapBuf rawHeapBuf_zero rawHeapBuf_ne_zero bupd_vecTail_to_raw
)
open LibsignalBinary.Proofs.Cli.MainRun1a (
  cliRunHintsSplit cliRunFnSplit runSymAddr runWpBlock runWpOps RunAbOk
  runRegsOfGprs runRegsOfSret run_wp_abi_0 run_wp_abi_1 run_wp_abi_sret
  instRunElimBupdWpOpsPure instRunElimBupdWpOpsLoad instRunElimBupdWpOpsStore instRunElimBupdWpOpsNil
  run_wpOps_elimBupd_call
)
open LibsignalBinary.Proofs.Cli.MainRun1b (
  sepExists_l pure_l exists_intro_r bupd_elim_l bupd_merge bupd_elim_2 bupd_elim_3
  bupd_forget_bytes bupd_forget_u64 elimBupd_runWpBlock_of_head_ok elimBupd_runWpOps_of_pureThenBupd
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue (run_b8_ok run_call_dealloc)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_54Atom
  lanon_003f00a79e91920624d59726495b7b90_67Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
  cst8Atom
)

/-! ## 1. Pure Helpers & Persistent ROData Extraction -/

private theorem leBytes128_word128_exact {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)]
  simp [h]

private theorem serviceIdParse_len_le_40 {s : List (BitVec 8)}
    {sid : Bool × List.Vector (BitVec 8) 16}
    (h : CryptoVerification.LibsignalTripleRatchetRepr.serviceIdParse uuidTryParse s = some sid) :
    s.length ≤ 40 := by
  unfold CryptoVerification.LibsignalTripleRatchetRepr.serviceIdParse
    CryptoVerification.LibsignalTripleRatchetRepr.tryParseHyphenated at h
  have hpni : CryptoVerification.LibsignalTripleRatchetRepr.pniPrefix.length = 4 := by
    rw [CryptoVerification.LibsignalTripleRatchetRepr.pniPrefix_word]; rfl
  by_cases hp : CryptoVerification.LibsignalTripleRatchetRepr.pniPrefix.isPrefixOf s = true
  · simp only [hp, ↓reduceIte, Option.map_eq_some_iff] at h
    rcases h with ⟨_, htry, _⟩; split at htry <;> try cases htry
    have hpre : 4 ≤ s.length := hpni ▸ List.IsPrefix.length_le (List.isPrefixOf_iff_prefix.mp hp)
    dsimp only [CryptoVerification.LibsignalTripleRatchetRepr.hyphenatedLength] at *
    simp only [List.length_drop, hpni] at *; omega
  · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
    rcases h with ⟨_, htry, _⟩; split at htry <;> try cases htry
    dsimp only [CryptoVerification.LibsignalTripleRatchetRepr.hyphenatedLength] at *; omega

theorem cliAddressAllocLen_le_40 (bs : List (BitVec 8)) : cliAddressAllocLen bs ≤ 40 := by
  unfold cliAddressAllocLen
  cases h : parseCliAddress uuidTryParse bs with
  | none => dsimp only; omega
  | some p =>
    rcases p with ⟨nameBs, devId⟩; dsimp only
    unfold parseCliAddress at h
    split at h <;> try cases h
    rename_i idx _
    cases hsid : CryptoVerification.LibsignalTripleRatchetRepr.serviceIdParse uuidTryParse (bs.take idx) with
    | none => simp [hsid] at h
    | some sid =>
      rw [hsid] at h; dsimp only at h
      split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact serviceIdParse_len_le_40 hsid

theorem cap_msb_false {cap : Nat} (h63 : cap < 2 ^ 63) : (BitVec.ofNat 64 cap).msb = false := by
  rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]; simp only [BitVec.toNat_ofNat]
  have hlt : cap < 2 ^ 64 := Nat.lt_trans h63 (by decide)
  rw [Nat.mod_eq_of_lt hlt]; omega

theorem cliRunEval_of_me_none (hops : CliHrmModelOps)
    (entries : FsPath → Option FsEntry) (call : CliCallVal) (st : StoresState)
    (input tape : List (BitVec 8))
    (hme : resolveOwnAddress? entries st.identityOwn = none) :
    cliRunEval hops entries call st input tape = .err := by
  cases call <;> simp [cliRunEval, hme]

theorem extract_ro_pts_bnd {atom : ObjDataAtom} {pl : LinkPlacement} {ctx : SepProp}
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide) :
    ctx ⊢ ⌜(pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  refine Entails.trans hro (pers_pair ?_ (roDataAtomLoaded_noRelocs hnorel hlen))
  refine Entails.trans (roDataAtomLoaded_bounds (atom := atom) (pl := pl)) ?_
  exact AtomSep.pure_elim fun h => AtomSep.pure_intro (by omega)

theorem hrm_to_main_data1 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ CliMainDataCtxPart1 pl :=
  Entails.trans h (by unfold CliAllLoadedCtx
                       LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx
                       LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainDataCtx; sep_cancel)

theorem hrm_to_main_data2 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ CliMainDataCtxPart2 pl :=
  Entails.trans h (by unfold CliAllLoadedCtx
                       LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx
                       LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainDataCtx; sep_cancel)

theorem hrm_ro_54 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_54Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)

theorem hrm_ro_67 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_67Atom pl :=
  Entails.trans (hrm_to_main_data2 h) (by unfold CliMainDataCtxPart2; sep_cancel)

private theorem dirEntrySliceOwn_to_drop (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64)
    (dq : Dfrac) :
    ∀ entries, DirEntrySliceOwn block basePtr dq entries =
      LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn block basePtr dq entries
  | [] => rfl
  | (_, _) :: rest => by
    dsimp only [DirEntrySliceOwn, LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn]
    rw [dirEntrySliceOwn_to_drop block (basePtr + 48#64) dq rest]

private theorem dirOwn_to_drop (block : BitVec 64 → Nat → SepProp) (ptr pathPtr : BitVec 64)
    (pathLen : Nat) (dq : Dfrac) (changed : List (List (BitVec 8) × List (BitVec 8))) :
    DirOwn block ptr pathPtr pathLen dq changed =
      LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn block ptr pathPtr pathLen dq changed := by
  unfold DirOwn LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn; congr 1; ext cap; congr 1; ext bufPtr
  by_cases hc : cap = 0
  · simp [hc]
  · simp [hc, dirEntrySliceOwn_to_drop]

private theorem ptsToU64_eq_u32_pair (addr : BitVec 64) (dq : Dfrac) (w : BitVec 64) :
    ptsToU64 addr dq w =
      (ptsToU32 addr dq (w.truncate 32) ∗ ptsToU32 (addr + 4#64) dq ((w >>> 32).truncate 32)) := by
  dsimp only [ptsToU64, ptsToU32]
  have hEq : leBytes64 w = leBytes32 (w.truncate 32) ++ leBytes32 ((w >>> 32).truncate 32) := by
    have h1 := AtomSep.leBytes64_eq_append32 w
    have hlo : w.extractLsb' 0 32 = w.truncate 32 := by
      ext i hi; simp [BitVec.truncate, BitVec.getElem_setWidth, BitVec.getElem_extractLsb']
    have hhi : w.extractLsb' 32 32 = (w >>> 32).truncate 32 := by
      ext i hi; simp [BitVec.truncate, BitVec.getElem_setWidth, BitVec.getElem_extractLsb']
    simpa [hlo, hhi] using h1
  rw [hEq, ptsTo_append (addr := addr) (by simp)]; simp

private theorem uninit_join {p : BitVec 64} {m n : Nat} (hmn : m + n ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) ⊢ ptsToUninit p (m + n) :=
  Entails.of_eq (ptsToUninit_add (addr := p) (m := m) (n := n) hmn).symm

private theorem bupd_reclaim_u8_err (p aPtr : BitVec 64) (len : Nat) (errInfo : Utf8ErrorInfo) :
    FromUtf8ResultOwn p aPtr len (some errInfo) ⊢
      |==> (ptsToU32 p .full 1#32 ∗ ptsToUninit (p + 4#64) 20) := by
  have hcore : ∀ (idx : Nat) (b0 b1 : BitVec 8),
      (ptsToU64 p .full 1#64 ∗ ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 idx) ∗
        ptsToU8 (p + 16#64) .full b0 ∗ ptsToU8 (p + 17#64) .full b1 ∗
        ptsToUninit (p + 18#64) 6) ⊢
      |==> (ptsToU32 p .full 1#32 ∗ ptsToUninit (p + 4#64) 20) := fun idx b0 b1 => by
    rw [ptsToU64_eq_u32_pair p .full 1#64, sepConj_assoc]; dsimp only [ptsToU8]
    simp only [
      show (1#64 : BitVec 64).truncate 32 = 1#32 from rfl,
      show (1#64 >>> 32 : BitVec 64).truncate 32 = 0#32 from rfl]
    refine Entails.trans (sepConj_mono Entails.rfl
      (sepConj_mono (bupd_forget_bytes (p + 4#64) (n := 4) _ (by decide))
        (sepConj_mono (bupd_forget_bytes (p + 8#64) (n := 8) (leBytes64 (BitVec.ofNat 64 idx)) (by simp [leBytes64]))
          (sepConj_mono (bupd_forget_bytes (p + 16#64) (n := 1) _ rfl)
            (sepConj_mono (bupd_forget_bytes (p + 17#64) (n := 1) _ rfl) (bupd_intro _)))))) ?_
    have h4 : (|==> ptsToUninit (p + 4#64) 4 ∗ |==> ptsToUninit (p + 8#64) 8 ∗
        |==> ptsToUninit (p + 16#64) 1 ∗ |==> ptsToUninit (p + 17#64) 1 ∗
        |==> ptsToUninit (p + 18#64) 6) ⊢ |==> ptsToUninit (p + 4#64) 20 := by
      refine Entails.trans (sepConj_mono_right _
        (Entails.trans (sepConj_mono_right _
          (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)))
          (bupd_merge _ _)))
        (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
      have hEq : ptsToUninit (p + 4#64) 20 =
          ptsToUninit (p + 4#64) 4 ∗ ptsToUninit (p + 8#64) 8 ∗
          ptsToUninit (p + 16#64) 1 ∗ ptsToUninit (p + 17#64) 1 ∗
          ptsToUninit (p + 18#64) 6 := by
        rw [ptsToUninit_add (addr := p + 4#64) (m := 4) (n := 16) (by decide),
            ptsToUninit_add (addr := (p + 4#64) + 4#64) (m := 8) (n := 8) (by decide),
            ptsToUninit_add (addr := ((p + 4#64) + 4#64) + 8#64) (m := 1) (n := 7) (by decide),
            ptsToUninit_add (addr := (((p + 4#64) + 4#64) + 8#64) + 1#64) (m := 1) (n := 6) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.of_eq hEq.symm
    refine Entails.trans (sepConj_mono_right _ h4) ?_
    exact Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono Entails.rfl)
  cases errInfo with
  | mk validUpTo errorLen =>
    cases errorLen with
    | none => dsimp only [FromUtf8ResultOwn]; exact sepExists_elim fun junk17 => hcore validUpTo 0#8 junk17
    | some el => dsimp only [FromUtf8ResultOwn]; exact hcore validUpTo 1#8 (BitVec.ofNat 8 el)

private theorem bupd_prep_overlap14 (dst : BitVec 64) :
    (ptsToU64 dst .full 0x656d726f666c616d#64 ∗ ptsToUninit (dst + 8#64) 6) ⊢
      |==> (ptsTo dst .full ((leBytes64 0x656d726f666c616d#64).take 6) ∗ ptsToUninit (dst + 6#64) 8) := by
  have hsplit : ptsToU64 dst .full 0x656d726f666c616d#64 =
      (ptsTo dst .full ((leBytes64 0x656d726f666c616d#64).take 6) ∗
       ptsTo (dst + 6#64) .full ((leBytes64 0x656d726f666c616d#64).drop 6)) := by
    dsimp only [ptsToU64]
    exact AtomSep.ptsTo_split_at (addr := dst) (dq := .full) (bs := leBytes64 0x656d726f666c616d#64)
      (n := 6) (by decide) (by decide)
  rw [hsplit]
  have hTail : (ptsTo (dst + 6#64) .full ((leBytes64 0x656d726f666c616d#64).drop 6) ∗ ptsToUninit (dst + 8#64) 6) ⊢
      |==> ptsToUninit (dst + 6#64) 8 := by
    refine Entails.trans (sepConj_mono_left _ (bupd_forget_bytes (dst + 6#64)
      ((leBytes64 0x656d726f666c616d#64).drop 6) (n := 2) (by decide))) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
    have hEq := ptsToUninit_add (addr := dst + 6#64) (m := 2) (n := 6) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hEq
    exact Entails.of_eq hEq.symm
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo dst .full ((leBytes64 0x656d726f666c616d#64).take 6) ∗
      (ptsTo (dst + 6#64) .full ((leBytes64 0x656d726f666c616d#64).drop 6) ∗ ptsToUninit (dst + 8#64) 6)) ?_
  exact Entails.trans (sepConj_mono_right _ hTail) (AtomSep.bupd_frame_l _ _)

private theorem spe14_pack (block : BitVec 64 → Nat → SepProp) (dst bufPtr w4 w5 : BitVec 64)
    (a b : List (BitVec 8)) (hdst : dst.toNat + 48 ≤ 2 ^ 64)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + 14 ≤ 2 ^ 64)
    (ha : a.length = 6) (hb : b.length = 8) :
    (ptsToU64 dst .full (speTagBaseWord + 1#64) ∗
      ptsToU64 (dst + 8#64) .full 14#64 ∗
      ptsToU64 (dst + 16#64) .full bufPtr ∗
      ptsToU64 (dst + 24#64) .full 14#64 ∗
      ptsToU64 (dst + 32#64) .full w4 ∗
      ptsToU64 (dst + 40#64) .full w5 ∗
      ptsTo bufPtr .full a ∗ ptsTo (bufPtr + 6#64) .full b ∗ block bufPtr 14) ⊢
      SignalProtocolErrorAnyOwn block dst .full := by
  have hDet : (ptsTo bufPtr .full a ∗ ptsTo (bufPtr + 6#64) .full b ∗ block bufPtr 14) ⊢
      SpeDetached6 block (speTagBaseWord + 1#64) 14#64 bufPtr 14#64 w4 w5 := by
    have hlen : (a ++ b).length = 14 := by rw [List.length_append, ha, hb]
    have happ := ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := a) (bs2 := b) (by omega)
    rw [ha] at happ; rw [← sepConj_assoc, ← happ, ← hlen]
    dsimp only [SpeDetached6]; unfold SpeDetached
    refine Entails.trans ?_
      (sepExists_intro _ (.withString 1 (a ++ b) (leBytes64 w4 ++ leBytes64 w5)))
    dsimp only
    refine Entails.trans ?_ (sepExists_intro _ (a ++ b).length)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    have htail : (leBytes64 w4 ++ leBytes64 w5).length = 16 := rfl
    refine pure_sepConj_intro_left ⟨by decide, htail, Nat.le_refl _, by omega, hne, by omega, rfl,
      by simp [List.append_assoc, hlen]⟩ ?_
    unfold VecU8Tail
    simp only [show (a ++ b).length ≠ 0 by omega, ↓reduceIte, Nat.sub_self, AtomSep.ptsToUninit_zero]; sep_perm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 dst .full (speTagBaseWord + 1#64) ∗
        ptsToU64 (dst + 8#64) .full 14#64 ∗ ptsToU64 (dst + 16#64) .full bufPtr ∗
        ptsToU64 (dst + 24#64) .full 14#64 ∗ ptsToU64 (dst + 32#64) .full w4 ∗
        ptsToU64 (dst + 40#64) .full w5) ∗
      (ptsTo bufPtr .full a ∗ ptsTo (bufPtr + 6#64) .full b ∗ block bufPtr 14)) ?_
  refine Entails.trans (sepConj_mono_right _ hDet) ?_
  exact Entails.trans (by sep_perm)
    (speAnyOwn_reattach6 block (dst := dst) (w0 := speTagBaseWord + 1#64) (w1 := 14#64)
      (w2 := bufPtr) (w3 := 14#64) (w4 := w4) (w5 := w5) hdst)

private theorem runArch_symAddr_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64} (sym : ProofLib.V4.SymId) :
    (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab).symAddr
      (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) sym = runSymAddr pl sym := rfl

private theorem run_wpOps_undef {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {ty : ProofLib.V4.Ty} {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp}
    (h : ∀ v : Val, v.ty = ty →
      P ⊢ wpOps (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab) .erased
        (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) {} ab (fun o _ => onExit o)
        rest (v :: env) k) :
    P ⊢ wpOps (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab) .erased
      (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) {} ab (fun o _ => onExit o)
      (.undef ty :: rest) env k := by
  change P ⊢ ∀ₛ v : Val, ⌜v.ty = ty⌝ -∗
    wpOps (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab) .erased
      (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) {} ab (fun o _ => onExit o)
      rest (v :: env) k
  refine AtomSep.sepForall_intro fun v => AtomSep.sepImp_intro ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) ?_
  exact pure_sepConj_elim_left (h v)

/-! ## 2. Symbol Address Resolution Helpers for Entry & Dispatch -/

private theorem runSymAddr_0 (pl : LinkPlacement) :
    runSymAddr pl 0 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 0) = none by decide]
  rw [show (cliRunHintsSplit.syms.find? fun s => s.sym == 0) =
    some { sym := 0, target := .atom lanon_003f00a79e91920624d59726495b7b90_54Atom.id 0, addend := 0 } by decide]
  exact LinkPlacement.resolveTarget_atom_zero pl _

private theorem runSymAddr_1 (pl : LinkPlacement) :
    runSymAddr pl 1 = pl.atomAddr LibsignalBinary.Generated.Cli.rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 1) =
    some { sym := 1, target := .atom LibsignalBinary.Generated.Cli.rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id 0,
           addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv } by decide]
  exact LinkPlacement.resolveTarget_atom_zero pl _

private theorem runSymAddr_2 (pl : LinkPlacement) :
    runSymAddr pl 2 = pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8" := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 2) =
    some { sym := 2, target := .sym "_RNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8" false,
           addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv } by decide]
  exact LinkPlacement.resolveTarget_sym_zero pl _ _

private theorem runSymAddr_3 (pl : LinkPlacement) :
    runSymAddr pl 3 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 3) =
    some { sym := 3, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
           addend := 0, ccId := 3, stackNeed := 0, flavor := .sysv } by decide]
  exact LinkPlacement.resolveTarget_sym_zero pl _ _

private theorem runSymAddr_4 (pl : LinkPlacement) :
    runSymAddr pl 4 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 4) =
    some { sym := 4, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
           addend := 0, ccId := 4, stackNeed := 0, flavor := .sysv } by decide]
  exact LinkPlacement.resolveTarget_sym_zero pl _ _

private theorem runSymAddr_5 (pl : LinkPlacement) :
    runSymAddr pl 5 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 5) = none by decide]
  rw [show (cliRunHintsSplit.syms.find? fun s => s.sym == 5) =
    some { sym := 5, target := .atom lanon_003f00a79e91920624d59726495b7b90_67Atom.id 0, addend := 0 } by decide]
  exact LinkPlacement.resolveTarget_atom_zero pl _

private theorem runSymAddr_9 (pl : LinkPlacement) :
    runSymAddr pl 9 = pl.atomAddr LibsignalBinary.Generated.Cli.rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom.id := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 9) =
    some { sym := 9, target := .atom LibsignalBinary.Generated.Cli.rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom.id 0,
           addend := 0, ccId := 5, stackNeed := 0, flavor := .sysv } by decide]
  exact LinkPlacement.resolveTarget_atom_zero pl _

/-! ## 3. Invalid UTF-8 Error Path (`B4 → (B5?) → B6 → B8`) -/

private theorem run_b6_err14_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    [hTailBupd : AtomSep.IPM.ElimBupd (tailPost [])]
    (m : MallocngIface onExit pl) (sretPtr callPtr storesPtr bufPtr : BitVec 64)
    (call : CliCallVal) (st : StoresState) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (hBufNe : bufPtr ≠ 0#64) (hBufBnd : bufPtr.toNat + 14 ≤ 2 ^ 64)
    (hRet : (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ ptsToUninit callPtr 56 ∗ m.Heap pa sa ∗ F) ⊢ retPost [])
    (hTail : (CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ ptsToUninit callPtr 56 ∗ m.Heap pa sa ∗ F) ⊢ tailPost []) :
    (ptsToUninit (ab 0) 10736 ∗
      ptsTo bufPtr .full ((leBytes64 0x656d726f666c616d#64).take 6) ∗
      ptsToU64 (bufPtr + 6#64) .full 0x656c69662064656d#64 ∗
      m.Block bufPtr 14 ∗
      ptsToUninit sretPtr 344 ∗
      StoresOwn pl m.Block storesPtr .full st ∗ CliCallOwn m.Block callPtr .full call ∗
      m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 6
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 callPtr, Val.int .w64 bufPtr] := by
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat prog_pure)
  dsimp only [wpOps]; prog_term
  rw [runArch_symAddr_eq, runSymAddr_0]
  have h1232Bnd48 : (ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (ab 0) 10736 ∗
      (ptsTo bufPtr .full ((leBytes64 0x656d726f666c616d#64).take 6) ∗
        ptsToU64 (bufPtr + 6#64) .full 0x656c69662064656d#64 ∗ m.Block bufPtr 14) ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
      CliCallOwn m.Block callPtr .full call ∗ m.Heap pa sa ∗ F) ?_
  refine run_b8_ok m sretPtr callPtr storesPtr
    (speTagBaseWord + 1#64) 14#64 bufPtr 14#64
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) 7#64
    _ F call st pa sa hpl_d hctx_d hrt hm hAb hsret hStack ?_ hRet hTail
  exact Entails.trans (by sep_perm)
    (spe14_pack m.Block (ab 0 + 1232#64) bufPtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) 7#64
      ((leBytes64 0x656d726f666c616d#64).take 6) (leBytes64 0x656c69662064656d#64)
      h1232Bnd48 hBufNe hBufBnd (by decide) (by decide))

private theorem run_b4_err14_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    [hTailBupd : AtomSep.IPM.ElimBupd (tailPost [])]
    (m : MallocngIface onExit pl) (sretPtr callPtr storesPtr aPtr bufPtr : BitVec 64)
    (aCap : Nat) (call : CliCallVal) (st : StoresState) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (ha63 : aCap < 2 ^ 63) (hBufNe : bufPtr ≠ 0#64) (hBufBnd : bufPtr.toNat + 14 ≤ 2 ^ 64)
    (hRet : (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ ptsToUninit callPtr 56 ∗ m.Heap pa sa ∗ F) ⊢ retPost [])
    (hTail : (CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ ptsToUninit callPtr 56 ∗ m.Heap pa sa ∗ F) ⊢ tailPost []) :
    (ctx ∗ ptsToUninit (ab 0) 10736 ∗
      ptsToUninit bufPtr 14 ∗ m.Block bufPtr 14 ∗
      RawHeapBuf m.Block aCap aPtr ∗
      ptsToUninit sretPtr 344 ∗
      StoresOwn pl m.Block storesPtr .full st ∗ CliCallOwn m.Block callPtr .full call ∗
      m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 4
        [Val.int .w64 bufPtr, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 callPtr, Val.int .w64 aPtr, Val.int .w64 (BitVec.ofNat 64 aCap)] := by
  have hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl := cliAllLoadedCtx_to_storesDrop hctx
  have hro67 : ctx ⊢ ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id) .discarded
      0x656d726f666c616d#64 ∗
      ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id + 6#64) .discarded
      0x656c69662064656d#64 :=
    Entails.trans (hrm_ro_67 hctx) (extract_malformed_words pl)
  refine Entails.trans (sepConj_mono_left _ hro67) ?_
  rw [ptsToUninit_add (addr := bufPtr) (m := 8) (n := 6) (by decide)]
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (prog_steps 1)
  rw [runArch_symAddr_eq, runSymAddr_5]
  v5_ipm_do (prog_steps 7)
  -- Prepare overlapping 14-byte write: split `bufPtr..bufPtr+8` at 6, merge `bufPtr+6..bufPtr+14` to uninit 8
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 bufPtr .full 0x656d726f666c616d#64 ∗ ptsToUninit (bufPtr + 8#64) 6) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_prep_overlap14 bufPtr)) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
  v5_ipm_do (repeat (first | prog_pure | prog_store))
  dsimp only [wpOps]; prog_term
  -- Drop persistent ROData atoms
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id) .discarded 0x656d726f666c616d#64 ∗
        ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id + 6#64) .discarded 0x656c69662064656d#64) ∗ _) ?_
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  have ha64 : aCap < 2 ^ 64 := Nat.lt_trans ha63 (by decide)
  by_cases ha0 : aCap = 0
  · subst ha0
    simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte, rawHeapBuf_zero]
    refine Entails.trans (by sep_perm)
      (run_b6_err14_ok m sretPtr callPtr storesPtr bufPtr call st pa sa F
        hpl_d hctx_d hrt hm hAb hsret hStack hBufNe hBufBnd hRet hTail)
  · have hNe : (BitVec.ofNat 64 aCap == 0#64) = false := by
      refine beq_false_of_ne ?_; intro h
      have hNat := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha64] at hNat; exact ha0 hNat
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block aCap aPtr ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (rawHeapBuf_ne_zero m.Block aPtr ha0))) ?_
    refine pure_l fun haNe => ?_
    prog_enter; v5_ipm_do (repeat prog_pure)
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit aPtr aCap ∗ m.Block aPtr aCap ∗ m.Heap pa sa ∗ _) ?_
    refine run_call_dealloc m aPtr aCap pa sa _ hpl_d hrt hm (by omega) haNe rfl ?_
    dsimp only [runWpOps, wpOps]; prog_term
    refine Entails.trans (by sep_perm)
      (run_b6_err14_ok m sretPtr callPtr storesPtr bufPtr call st pa sa F
        hpl_d hctx_d hrt hm hAb hsret hStack hBufNe hBufBnd hRet hTail)

/-! ## 4. `Call` Tag Dispatch (`B22 → B23/B35 → B52/B24/B36/B62`) -/

theorem run_b22_dispatch_send_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (block : BitVec 64 → Nat → SepProp)
    (storesPtr sretPtr lCapW callPtr inPtr inLen lPtr : BitVec 64)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (F : SepProp)
    (hB36 : ∀ (tail16 : List (BitVec 8)),
      callPtr.toNat + 56 ≤ 2 ^ 64 → tail16.length = 16 →
      (CliAddressOwn block (callPtr + 8#64) .full rName rDev ∗
        ptsToU64 callPtr .full (speTagBaseWord + 2#64) ∗
        ptsTo (callPtr + 40#64) .full tail16 ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 36
          [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 lCapW,
           Val.int .w64 callPtr, Val.int .w64 (ab 0 + 1232#64), Val.int .w64 (ab 0 + 5968#64),
           Val.int .w64 inPtr, Val.int .w64 inLen, Val.int .w64 lPtr]) :
    (CliCallOwn block callPtr .full (.send rName rDev) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 22
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 lCapW,
         Val.int .w64 callPtr, Val.int .w64 inPtr, Val.int .w64 inLen,
         Val.int .w64 (ab 0 + 10736#64), Val.int .w64 lPtr] := by
  dsimp only [CliCallOwn]
  refine sepExists_l fun tail16 => pure_l fun ⟨hcall56, htail16⟩ => ?_
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  simp only [show (speTagBaseWord + 2#64).slt 0#64 = true by decide, ↓reduceIte]
  split_ifs with h1
  · prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    split_ifs with h2
    · exfalso; exact (by decide : ¬ _) h2
    · refine Entails.trans (by sep_perm) (hB36 tail16 hcall56 htail16)
  · exfalso; exact h1 (by decide)

theorem run_b22_dispatch_recv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (block : BitVec 64 → Nat → SepProp)
    (storesPtr sretPtr lCapW callPtr inPtr inLen lPtr : BitVec 64)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (F : SepProp)
    (hB62 : ∀ (tail16 : List (BitVec 8)),
      callPtr.toNat + 56 ≤ 2 ^ 64 → tail16.length = 16 →
      (CliAddressOwn block (callPtr + 8#64) .full rName rDev ∗
        ptsToU64 callPtr .full (speTagBaseWord + 3#64) ∗
        ptsTo (callPtr + 40#64) .full tail16 ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 62
          [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 lCapW,
           Val.int .w64 callPtr, Val.int .w64 (ab 0 + 1232#64), Val.int .w64 (ab 0 + 5968#64),
           Val.int .w64 inPtr, Val.int .w64 inLen, Val.int .w64 lPtr]) :
    (CliCallOwn block callPtr .full (.recv rName rDev) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 22
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 lCapW,
         Val.int .w64 callPtr, Val.int .w64 inPtr, Val.int .w64 inLen,
         Val.int .w64 (ab 0 + 10736#64), Val.int .w64 lPtr] := by
  dsimp only [CliCallOwn]
  refine sepExists_l fun tail16 => pure_l fun ⟨hcall56, htail16⟩ => ?_
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  simp only [show (speTagBaseWord + 3#64).slt 0#64 = true by decide, ↓reduceIte]
  split_ifs with h1
  · prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    split_ifs with h2
    · refine Entails.trans (by sep_perm) (hB62 tail16 hcall56 htail16)
    · exfalso; exact h2 (by decide)
  · exfalso; exact h1 (by decide)

theorem run_b22_dispatch_init_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (block : BitVec 64 → Nat → SepProp)
    (storesPtr sretPtr lCapW callPtr inPtr inLen lPtr : BitVec 64)
    (rName bundleDir : List (BitVec 8)) (rDev : BitVec 8) (F : SepProp)
    (hB52 : (CliCallOwn block callPtr .full (.init rName rDev bundleDir) ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 52
          [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 lCapW,
           Val.int .w64 callPtr, Val.int .w64 lPtr]) :
    (CliCallOwn block callPtr .full (.init rName rDev bundleDir) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 22
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 lCapW,
         Val.int .w64 callPtr, Val.int .w64 inPtr, Val.int .w64 inLen,
         Val.int .w64 (ab 0 + 10736#64), Val.int .w64 lPtr] := by
  dsimp only [CliCallOwn]
  refine pure_l fun hcall56 => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ CliAddressOwn block callPtr .full rName rDev ∗ RustVecU8Own block (callPtr + 32#64) .full bundleDir ∗ F) ?_
  dsimp only [CliAddressOwn]
  refine sepExists_l fun pad7 => pure_l fun ⟨haddr32, hpad7⟩ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ RustVecU8Own block callPtr .full rName ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by dsimp only [RustVecU8Own]; exact Entails.rfl)) ?_
  refine sepExists_l fun rCap => sepExists_l fun rPtr =>
    pure_l fun ⟨hvec24, hrLe, hr63, hrNe, hrBnd⟩ => ?_
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  have hSlt : BitVec.slt (BitVec.ofNat 64 rCap) 0#64 = false := by
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not]
    have hlt : rCap < 2 ^ 64 := Nat.lt_trans hr63 (by decide)
    have hmsb : (BitVec.ofNat 64 rCap).msb = false := cap_msb_false hr63
    rw [BitVec.toInt_eq_toNat_of_msb hmsb]
    simp; omega
  simp only [hSlt, Bool.false_eq_true, ↓reduceIte]
  simp only [show (!1#64 - 1#64 == 0#64 &&
      !(1#64 - 1#64).slt 0#64 != ProofLib.V4.evalOvfPred ProofLib.V4.OvfPred.subS ProofLib.V4.W.w64 1#64 1#64) = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
  -- Repack `CliCallOwn`
  have hRepack : (ptsToU64 callPtr .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (callPtr + 8#64) .full rPtr ∗
      ptsToU64 (callPtr + 16#64) .full (BitVec.ofNat 64 rName.length) ∗
      (if rCap = 0 then emp else ptsTo rPtr .full rName ∗
        ptsToUninit (rPtr + BitVec.ofNat 64 rName.length) (rCap - rName.length) ∗ block rPtr rCap) ∗
      ptsToU8 (callPtr + 24#64) .full rDev ∗
      ptsTo (callPtr + 25#64) .full pad7 ∗
      RustVecU8Own block (callPtr + 32#64) .full bundleDir) ⊢
      CliCallOwn block callPtr .full (.init rName rDev bundleDir) := by
    unfold CliCallOwn
    refine pure_sepConj_intro_left hcall56 ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU64 callPtr .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (callPtr + 8#64) .full rPtr ∗
          ptsToU64 (callPtr + 16#64) .full (BitVec.ofNat 64 rName.length) ∗
          (if rCap = 0 then emp else ptsTo rPtr .full rName ∗
            ptsToUninit (rPtr + BitVec.ofNat 64 rName.length) (rCap - rName.length) ∗ block rPtr rCap)) ∗
          ptsToU8 (callPtr + 24#64) .full rDev ∗ ptsTo (callPtr + 25#64) .full pad7) ∗
        RustVecU8Own block (callPtr + 32#64) .full bundleDir) ?_
    refine sepConj_mono ?_ Entails.rfl
    unfold CliAddressOwn
    refine exists_intro_r pad7 (pure_sepConj_intro_left ⟨haddr32, hpad7⟩ ?_)
    refine sepConj_mono ?_ Entails.rfl
    unfold RustVecU8Own
    refine exists_intro_r rCap (exists_intro_r rPtr (pure_sepConj_intro_left ⟨hvec24, hrLe, hr63, hrNe, hrBnd⟩ ?_))
    simp only [↓reduceIte]; exact Entails.rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 callPtr .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (callPtr + 8#64) .full rPtr ∗
        ptsToU64 (callPtr + 16#64) .full (BitVec.ofNat 64 rName.length) ∗
        (if rCap = 0 then emp else ptsTo rPtr .full rName ∗
          ptsToUninit (rPtr + BitVec.ofNat 64 rName.length) (rCap - rName.length) ∗ block rPtr rCap) ∗
        ptsToU8 (callPtr + 24#64) .full rDev ∗
        ptsTo (callPtr + 25#64) .full pad7 ∗
        RustVecU8Own block (callPtr + 32#64) .full bundleDir) ∗ F) ?_
  exact Entails.trans (sepConj_mono_left _ hRepack) hB52

theorem run_b22_dispatch_keygen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (block : BitVec 64 → Nat → SepProp)
    (storesPtr sretPtr lCapW callPtr inPtr inLen lPtr : BitVec 64)
    (meName : List (BitVec 8)) (meDev : BitVec 8) (n : BitVec 32) (F : SepProp)
    (hB24 : (CliCallOwn block callPtr .full (.keygen meName meDev n) ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 24
          [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 lCapW,
           Val.int .w64 callPtr, Val.int .w64 (ab 0 + 5968#64), Val.int .w64 (ab 0 + 10736#64),
           Val.int .w64 lPtr]) :
    (CliCallOwn block callPtr .full (.keygen meName meDev n) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 22
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 lCapW,
         Val.int .w64 callPtr, Val.int .w64 inPtr, Val.int .w64 inLen,
         Val.int .w64 (ab 0 + 10736#64), Val.int .w64 lPtr] := by
  dsimp only [CliCallOwn]
  refine sepExists_l fun tail12 => pure_l fun ⟨hcall56, htail12⟩ => ?_
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  simp only [show speTagBaseWord.slt 0#64 = true by decide, ↓reduceIte]
  split_ifs with h1
  · exfalso; exact (by decide : ¬ _) h1
  · prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    split_ifs with h2
    · exfalso; exact (by decide : ¬ _) h2
    · have hRepack : (ptsToU64 callPtr .full 0x8000000000000000#64 ∗
          CliAddressOwn block (callPtr + 8#64) .full meName meDev ∗
          ptsToU32 (callPtr + 40#64) .full n ∗ ptsTo (callPtr + 44#64) .full tail12) ⊢
          CliCallOwn block callPtr .full (.keygen meName meDev n) := by
        unfold CliCallOwn
        exact exists_intro_r tail12 (pure_sepConj_intro_left ⟨hcall56, htail12⟩ (by sep_perm))
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 callPtr .full 0x8000000000000000#64 ∗
            CliAddressOwn block (callPtr + 8#64) .full meName meDev ∗
            ptsToU32 (callPtr + 40#64) .full n ∗ ptsTo (callPtr + 44#64) .full tail12) ∗ F) ?_
      exact Entails.trans (sepConj_mono_left _ hRepack) hB24

/-! ## 5. Entry Prologue (`B0 → B1/B7 → B2..B6 / B19..B21/B50..B51 → B22`) -/

private theorem carve_ab0_b0 (ab0 : BitVec 64) :
    ptsToUninit ab0 10736 =
      ptsToUninit ab0 8 ∗ ptsToUninit (ab0 + 8#64) 1224 ∗
      ptsToUninit (ab0 + 1232#64) 48 ∗ ptsToUninit (ab0 + 1280#64) 1264 ∗
      ptsToUninit (ab0 + 2544#64) 8 ∗ ptsToUninit (ab0 + 2552#64) 4088 ∗
      ptsToUninit (ab0 + 6640#64) 8 ∗ ptsToUninit (ab0 + 6648#64) 4088 := by
  rw [ptsToUninit_add (addr := ab0) (m := 8) (n := 10728) (by decide),
      ptsToUninit_add (addr := ab0 + 8#64) (m := 1224) (n := 9504) (by decide),
      ptsToUninit_add (addr := (ab0 + 8#64) + 1224#64) (m := 48) (n := 9456) (by decide),
      ptsToUninit_add (addr := ((ab0 + 8#64) + 1224#64) + 48#64) (m := 1264) (n := 8192) (by decide),
      ptsToUninit_add (addr := (((ab0 + 8#64) + 1224#64) + 48#64) + 1264#64) (m := 8) (n := 8184) (by decide),
      ptsToUninit_add (addr := ((((ab0 + 8#64) + 1224#64) + 48#64) + 1264#64) + 8#64) (m := 4088) (n := 4096) (by decide),
      ptsToUninit_add (addr := (((((ab0 + 8#64) + 1224#64) + 48#64) + 1264#64) + 8#64) + 4088#64) (m := 8) (n := 4088) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem bupd_rejoin_b0_probes (ab0 : BitVec 64) :
    (ptsToU64 ab0 .full 0#64 ∗ ptsToUninit (ab0 + 8#64) 1224 ∗
      ptsToUninit (ab0 + 1280#64) 1264 ∗ ptsToU64 (ab0 + 2544#64) .full 0#64 ∗
      ptsToUninit (ab0 + 2552#64) 4088 ∗ ptsToU64 (ab0 + 6640#64) .full 0#64 ∗
      ptsToUninit (ab0 + 6648#64) 4088) ⊢
      |==> (ptsToUninit ab0 1232 ∗ ptsToUninit (ab0 + 1280#64) 9456) := by
  have h1 : (ptsToU64 ab0 .full 0#64 ∗ ptsToUninit (ab0 + 8#64) 1224) ⊢ |==> ptsToUninit ab0 1232 := by
    refine Entails.trans (sepConj_mono_left _ (bupd_forget_bytes ab0 (leBytes64 0#64) (n := 8) (by decide)))
      (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
    exact uninit_join (by decide)
  have h2 : (ptsToUninit (ab0 + 1280#64) 1264 ∗ ptsToU64 (ab0 + 2544#64) .full 0#64 ∗
      ptsToUninit (ab0 + 2552#64) 4088 ∗ ptsToU64 (ab0 + 6640#64) .full 0#64 ∗
      ptsToUninit (ab0 + 6648#64) 4088) ⊢ |==> ptsToUninit (ab0 + 1280#64) 9456 := by
    refine Entails.trans (sepConj_mono Entails.rfl
      (sepConj_mono (bupd_forget_bytes (ab0 + 2544#64) (leBytes64 0#64) (n := 8) (by decide))
        (sepConj_mono Entails.rfl
          (sepConj_mono (bupd_forget_bytes (ab0 + 6640#64) (leBytes64 0#64) (n := 8) (by decide)) Entails.rfl)))) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (|==> ptsToUninit (ab0 + 2544#64) 8 ∗ |==> ptsToUninit (ab0 + 6640#64) 8) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_merge _ _))
      (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
    have hEq : ptsToUninit (ab0 + 1280#64) 9456 =
        ptsToUninit (ab0 + 1280#64) 1264 ∗ ptsToUninit (ab0 + 2544#64) 8 ∗
        ptsToUninit (ab0 + 2552#64) 4088 ∗ ptsToUninit (ab0 + 6640#64) 8 ∗
        ptsToUninit (ab0 + 6648#64) 4088 := by
      rw [ptsToUninit_add (addr := ab0 + 1280#64) (m := 1264) (n := 8192) (by decide),
          ptsToUninit_add (addr := (ab0 + 1280#64) + 1264#64) (m := 8) (n := 8184) (by decide),
          ptsToUninit_add (addr := ((ab0 + 1280#64) + 1264#64) + 8#64) (m := 4088) (n := 4096) (by decide),
          ptsToUninit_add (addr := (((ab0 + 1280#64) + 1264#64) + 8#64) + 4088#64) (m := 8) (n := 4088) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hEq]; sep_perm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 ab0 .full 0#64 ∗ ptsToUninit (ab0 + 8#64) 1224) ∗
      (ptsToUninit (ab0 + 1280#64) 1264 ∗ ptsToU64 (ab0 + 2544#64) .full 0#64 ∗
       ptsToUninit (ab0 + 2552#64) 4088 ∗ ptsToU64 (ab0 + 6640#64) .full 0#64 ∗
       ptsToUninit (ab0 + 6648#64) 4088)) ?_
  exact Entails.trans (sepConj_mono h1 h2) (bupd_merge _ _)

private theorem rejoin_ab0_1232 (ab0 : BitVec 64) :
    (ptsToUninit ab0 1232 ∗ ptsToUninit (ab0 + 1232#64) 48 ∗ ptsToUninit (ab0 + 1280#64) 9456) ⊢
      ptsToUninit ab0 10736 := by
  have hEq : ptsToUninit ab0 10736 =
      ptsToUninit ab0 1232 ∗ ptsToUninit (ab0 + 1232#64) 48 ∗ ptsToUninit (ab0 + 1280#64) 9456 := by
    rw [ptsToUninit_add (addr := ab0) (m := 1232) (n := 9504) (by decide),
        ptsToUninit_add (addr := ab0 + 1232#64) (m := 48) (n := 9456) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.of_eq hEq.symm

private theorem rejoin_ab0_5968 (ab0 : BitVec 64) :
    (ptsToUninit ab0 5968 ∗ ptsToUninit (ab0 + 5968#64) 32 ∗ ptsToUninit (ab0 + 6000#64) 4736) ⊢
      ptsToUninit ab0 10736 := by
  have hEq : ptsToUninit ab0 10736 =
      ptsToUninit ab0 5968 ∗ ptsToUninit (ab0 + 5968#64) 32 ∗ ptsToUninit (ab0 + 6000#64) 4736 := by
    rw [ptsToUninit_add (addr := ab0) (m := 5968) (n := 4768) (by decide),
        ptsToUninit_add (addr := ab0 + 5968#64) (m := 32) (n := 4736) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.of_eq hEq.symm

private theorem split_ab0_464_5968 (ab0 : BitVec 64) :
    ptsToUninit ab0 10736 =
      ptsToUninit ab0 464 ∗ ptsToUninit (ab0 + 464#64) 16 ∗
      ptsToUninit (ab0 + 480#64) 5488 ∗ ptsToUninit (ab0 + 5968#64) 32 ∗
      ptsToUninit (ab0 + 6000#64) 4736 := by
  rw [ptsToUninit_add (addr := ab0) (m := 464) (n := 10272) (by decide),
      ptsToUninit_add (addr := ab0 + 464#64) (m := 16) (n := 10256) (by decide),
      ptsToUninit_add (addr := (ab0 + 464#64) + 16#64) (m := 5488) (n := 4768) (by decide),
      ptsToUninit_add (addr := ((ab0 + 464#64) + 16#64) + 5488#64) (m := 32) (n := 4736) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem rejoin_ab0_480_5968 (ab0 : BitVec 64) :
    (ptsToUninit (ab0 + 480#64) 5488 ∗ ptsToUninit (ab0 + 5968#64) 32 ∗ ptsToUninit (ab0 + 6000#64) 4736) ⊢
      ptsToUninit (ab0 + 480#64) 10256 := by
  have hEq : ptsToUninit (ab0 + 480#64) 10256 =
      ptsToUninit (ab0 + 480#64) 5488 ∗ ptsToUninit (ab0 + 5968#64) 32 ∗ ptsToUninit (ab0 + 6000#64) 4736 := by
    rw [ptsToUninit_add (addr := ab0 + 480#64) (m := 5488) (n := 4768) (by decide),
        ptsToUninit_add (addr := (ab0 + 480#64) + 5488#64) (m := 32) (n := 4736) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.of_eq hEq.symm

/-- Entry prologue of `libsignal_cli::run` (`B0..B7`, `B19..B21`, `B50..B51`) over `MallocngIface`.
Resolves `s.identity.address()?`: on `Dir::get` error or invalid UTF-8, cleans up and returns via
`B8` (`CliRunResultOwn ... none`); on valid UTF-8, parses `address` and hands off to `B22`
(`hNone` when `parseCliAddress = none`, `hSome` when `parseCliAddress = some (lName, lDev)`). -/
theorem run_b0_entry_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    [hTailBupd : AtomSep.IPM.ElimBupd (tailPost [])]
    (m : MallocngIface onExit pl) (deps : CliMainRunLeafDeps onExit pl ctx m)
    (sretPtr callPtr storesPtr inPtr : BitVec 64)
    (dqFs : Dfrac) (tree : FsTree) (call : CliCallVal) (st : StoresState)
    (inLen physAvail slotsAvail : Nat) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hStack : 8672 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ maxCallee)
    (hVr : LibsignalBinary.Proofs.Cli.StoresDefs.DirValidRead tree [] st.identityOwn addressFileBytes)
    (hPhys : DIR_GET_PHYS + Nat.max (mallocPhysCost 14) 1200040 ≤ physAvail)
    (hSlots : DIR_GET_SLOTS + Nat.max (mallocSlotsCost 14) 32 ≤ slotsAvail)
    (hEarlyRet :
      resolveOwnAddress? tree.entries st.identityOwn = none →
      ∀ pa sa, physAvail - DIR_GET_PHYS - mallocPhysCost 14 ≤ pa →
        slotsAvail - DIR_GET_SLOTS - mallocSlotsCost 14 ≤ sa →
        (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
          ptsToUninit storesPtr 320 ∗ ptsToUninit callPtr 56 ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa ∗ F) ⊢ retPost [])
    (hEarlyTail :
      resolveOwnAddress? tree.entries st.identityOwn = none →
      ∀ pa sa, physAvail - DIR_GET_PHYS - mallocPhysCost 14 ≤ pa →
        slotsAvail - DIR_GET_SLOTS - mallocSlotsCost 14 ≤ sa →
        (CliRunResultOwn pl m.Block sretPtr none ∗
          ptsToUninit storesPtr 320 ∗ ptsToUninit callPtr 56 ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa ∗ F) ⊢ tailPost [])
    (hNone :
      resolveOwnAddress? tree.entries st.identityOwn = none →
      ∀ (lPtr : BitVec 64) (pa sa : Nat),
        physAvail - DIR_GET_PHYS - 1200040 ≤ pa → slotsAvail - DIR_GET_SLOTS - 32 ≤ sa →
        (ctx ∗ ptsToUninit (ab 0) 10736 ∗ ptsToUninit sretPtr 344 ∗
          CliCallOwn m.Block callPtr .full call ∗ StoresOwn pl m.Block storesPtr .full st ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 22
            [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 vecNoneNicheWord,
             Val.int .w64 callPtr, Val.int .w64 inPtr, Val.int .w64 (BitVec.ofNat 64 inLen),
             Val.int .w64 (ab 0 + 10736#64), Val.int .w64 lPtr])
    (hSome :
      ∀ (lName : List (BitVec 8)) (lDev : BitVec 8),
        resolveOwnAddress? tree.entries st.identityOwn = some (lName, lDev) →
        ∀ (lCap : Nat) (lPtr : BitVec 64) (padMe7 : List (BitVec 8)) (pa sa : Nat),
          lName.length ≤ lCap → lCap < 2 ^ 63 → lPtr ≠ 0#64 → lPtr.toNat + lCap ≤ 2 ^ 64 →
          padMe7.length = 7 →
          physAvail - DIR_GET_PHYS - 1200040 ≤ pa → slotsAvail - DIR_GET_SLOTS - 32 ≤ sa →
          (ctx ∗ ptsToUninit (ab 0) 464 ∗
            ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
            ptsToUninit (ab 0 + 480#64) 10256 ∗
            ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
            ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full call ∗
            StoresOwn pl m.Block storesPtr .full st ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa ∗ F) ⊢
            runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 22
              [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
               Val.int .w64 callPtr, Val.int .w64 inPtr, Val.int .w64 (BitVec.ofNat 64 inLen),
               Val.int .w64 (ab 0 + 10736#64), Val.int .w64 lPtr]) :
    (ctx ∗ ptsToUninit (ab 0) 10736 ∗ ptsToUninit sretPtr 344 ∗
      CliCallOwn m.Block callPtr .full call ∗ StoresOwn pl m.Block storesPtr .full st ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 0
        [Val.int .w64 sretPtr, Val.int .w64 callPtr, Val.int .w64 storesPtr,
         Val.int .w64 inPtr, Val.int .w64 (BitVec.ofNat 64 inLen)] := by
  have hAbMin : maxCallee ≤ (ab 0).toNat := hAb.2.1
  have hAbAl : (ab 0).toNat % 16 = 0 := hAb.2.2.1
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have hpl_d : CliStoresDropPlacement pl := hpl.storesDrop
  have hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl := cliAllLoadedCtx_to_storesDrop hctx
  have h1232Nz : ab 0 + 1232#64 ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add, show (1232#64 : BitVec 64).toNat = 1232 from rfl,
        show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)] at this; omega
  have h1232Al : (ab 0 + 1232#64).toNat % 8 = 0 := by
    have hmod : ((ab 0).toNat + 1232) % 2 ^ 64 = (ab 0).toNat + 1232 := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add, show (1232#64 : BitVec 64).toNat = 1232 from rfl, hmod]; omega
  have h1232Bnd48 : (ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1232#64 : BitVec 64).toNat = 1232 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have h5968Bnd32 : (ab 0 + 5968#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (5968#64 : BitVec 64).toNat = 5968 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  -- Duplicate `ctx` to extract `lanon_..._54Atom` (`"me.txt"`, 7 bytes).
  have hro54 := extract_ro_pts_bnd (hrm_ro_54 hctx)
  refine Entails.trans (sepConj_mono_left _ (pers_pair Entails.rfl hro54)) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id).toNat +
        lanon_003f00a79e91920624d59726495b7b90_54Atom.bytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded
        lanon_003f00a79e91920624d59726495b7b90_54Atom.bytes) ∗ _) ?_
  refine pure_l fun h54Bnd => ?_
  rw [show lanon_003f00a79e91920624d59726495b7b90_54Atom.bytes = addressFileBytes from rfl] at h54Bnd ⊢
  rw [carve_ab0_b0 (ab 0)]
  dsimp only [runWpBlock]; prog_enter
  -- Step `B0` up to `Op.call 1 1` (`Dir::get`).
  v5_ipm_do (prog_steps 26)
  -- Rejoin probe stores into `ptsToUninit (ab 0) 1232` and `ptsToUninit (ab 0 + 1280) 9456`.
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 1224 ∗
        ptsToUninit (ab 0 + 1280#64) 1264 ∗ ptsToU64 (ab 0 + 2544#64) .full 0#64 ∗
        ptsToUninit (ab 0 + 2552#64) 4088 ∗ ptsToU64 (ab 0 + 6640#64) .full 0#64 ∗
        ptsToUninit (ab 0 + 6648#64) 4088) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_rejoin_b0_probes (ab 0))) ?_
  refine @bupd_elim_l _ _ _ (run_wpOps_elimBupd_call (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 1) (cc := 1) (argVars := _) (rest := _) (env := _) (k := _) (by decide)) ?_
  -- Open `StoresOwn` to get `DirOwn` for `identityOwn`.
  refine Entails.trans (by sep_perm : _ ⊢ StoresOwn pl m.Block storesPtr .full st ∗ _) ?_
  dsimp only [StoresOwn]; refine pure_l fun _ => ?_
  rw [dirOwn_to_drop m.Block storesPtr 1#64 0 .full st.identityOwn]
  have hDirStk : (dirGetSpec m (ab 0 + 1232#64) storesPtr 1#64
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
      .full .discarded .discarded dqFs tree [] st.identityOwn addressFileBytes physAvail slotsAvail).stackNeed ≤ maxCallee := by
    dsimp only [dirGetSpec]; clear * - hStack; simp only [Nat.max_def]; split_ifs <;> omega
  have hDirOk := deps.dir_get_ok (ab 0 + 1232#64) storesPtr 1#64
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
    .full .discarded .discarded dqFs tree [] st.identityOwn addressFileBytes physAvail slotsAvail
  refine Entails.trans ?_
    (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := [ab 0 + 1232#64, storesPtr, pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id, 7#64])
      (abi := dirGetSpec m (ab 0 + 1232#64) storesPtr 1#64
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
        .full .discarded .discarded dqFs tree [] st.identityOwn addressFileBytes physAvail slotsAvail)
      1 1 4 hDirStk hDirOk (runSymAddr_1 pl) (by decide)
      (by simp only [ProofLib.V4.envGetList, List.map, ProofLib.V4.envGet, runArch_symAddr_eq, runSymAddr_0]; rfl) rfl
      (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [dirGetSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by
    rw [← emp_sepConj (ptsToUninit (ab 0 + 1232#64) 48), ← ptsTo_nil 1#64 .discarded]
    sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 48 ∗
        LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn m.Block storesPtr 1#64 0 .full st.identityOwn ∗
        ptsTo 1#64 .discarded [] ∗
        ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded addressFileBytes ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail) ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, h1232Bnd48, by decide, h54Bnd, hVr, by omega, by omega⟩ Entails.rfl)
    (AtomSep.sepImp_intro ?_)
  -- Post `Dir::get`: refold `StoresOwn`, drop ROData `"me.txt"`.
  dsimp only [runWpOps]
  have hStoresBack :
      (LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn m.Block storesPtr 1#64 0 .full st.identityOwn ∗
        DirOwn m.Block (storesPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full st.identityPeers ∗
        DirOwn m.Block (storesPtr + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
        DirOwn m.Block (storesPtr + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
        DirOwn m.Block (storesPtr + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
        DirOwn m.Block (storesPtr + 200#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
        DirOwn m.Block (storesPtr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full st.sessions ∗
        DirOwn m.Block (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir) ⊢
      StoresOwn pl m.Block storesPtr .full st := by
    rw [← dirOwn_to_drop m.Block storesPtr 1#64 0 .full st.identityOwn]
    exact pure_sepConj_intro_left hstores (by sep_perm)
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo 1#64 .discarded [] ∗ ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded addressFileBytes) ∗
      (LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn m.Block storesPtr 1#64 0 .full st.identityOwn ∗
        DirOwn m.Block (storesPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full st.identityPeers ∗
        DirOwn m.Block (storesPtr + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
        DirOwn m.Block (storesPtr + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
        DirOwn m.Block (storesPtr + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
        DirOwn m.Block (storesPtr + 200#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
        DirOwn m.Block (storesPtr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full st.sessions ∗
        DirOwn m.Block (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir) ∗ _) ?_
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine Entails.trans (sepConj_mono_left _ hStoresBack) ?_
  set pa1 := physAvail - DIR_GET_PHYS
  set sa1 := slotsAvail - DIR_GET_SLOTS
  cases hdg : dirGetOpt tree.entries [] st.identityOwn addressFileBytes with
  | none =>
    have hme : resolveOwnAddress? tree.entries st.identityOwn = none := by
      simp [resolveOwnAddress?, hdg]
    dsimp only [ResultNeg2AnyErrOwn]
    refine Entails.trans (by sep_perm : _ ⊢ SignalProtocolErrorAnyOwn m.Block (ab 0 + 1232#64) .full ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (speAnyOwn_detach6 m.Block (ab 0 + 1232#64))) ?_
    refine sepExists_l fun w0 => sepExists_l fun w1 => sepExists_l fun w2 =>
      sepExists_l fun w3 => sepExists_l fun w4 => sepExists_l fun w5 =>
      pure_l fun ⟨_, hne2, _⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    have hNeM2 : ((w0 + 2#64) == 0#64) = false := by
      refine beq_false_of_ne ?_; intro h; apply hne2
      dsimp only [resultOkNeg2Word]; bv_omega
    simp only [hNeM2, Bool.not_false, ↓reduceIte]
    -- Enter `B7`, load `w4, w5`, forget `ab 0 + 1232..1280`, jump to `B8`!
    prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    have hForget48 : (ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsToU64 (ab 0 + 1240#64) .full w1 ∗
        ptsToU64 (ab 0 + 1248#64) .full w2 ∗ ptsToU64 (ab 0 + 1256#64) .full w3 ∗
        ptsToU64 (ab 0 + 1264#64) .full w4 ∗ ptsToU64 (ab 0 + 1272#64) .full w5) ⊢
        |==> ptsToUninit (ab 0 + 1232#64) 48 := by
      refine Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 1232#64) w0)
        (sepConj_mono (bupd_forget_u64 (ab 0 + 1240#64) w1)
          (sepConj_mono (bupd_forget_u64 (ab 0 + 1248#64) w2)
            (sepConj_mono (bupd_forget_u64 (ab 0 + 1256#64) w3)
              (sepConj_mono (bupd_forget_u64 (ab 0 + 1264#64) w4)
                (bupd_forget_u64 (ab 0 + 1272#64) w5)))))) ?_
      refine Entails.trans (sepConj_mono_right _
        (Entails.trans (sepConj_mono_right _
          (Entails.trans (sepConj_mono_right _
            (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)))
            (bupd_merge _ _)))
          (bupd_merge _ _)))
        (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
      have hEq : ptsToUninit (ab 0 + 1232#64) 48 =
          ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗
          ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗
          ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1272#64) 8 := by
        rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 40) (by decide),
            ptsToUninit_add (addr := (ab 0 + 1232#64) + 8#64) (m := 8) (n := 32) (by decide),
            ptsToUninit_add (addr := ((ab 0 + 1232#64) + 8#64) + 8#64) (m := 8) (n := 24) (by decide),
            ptsToUninit_add (addr := (((ab 0 + 1232#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 16) (by decide),
            ptsToUninit_add (addr := ((((ab 0 + 1232#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.of_eq hEq.symm
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsToU64 (ab 0 + 1240#64) .full w1 ∗
          ptsToU64 (ab 0 + 1248#64) .full w2 ∗ ptsToU64 (ab 0 + 1256#64) .full w3 ∗
          ptsToU64 (ab 0 + 1264#64) .full w4 ∗ ptsToU64 (ab 0 + 1272#64) .full w5) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hForget48) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 8 (by decide) _) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ ctx ∗ (ptsToUninit (ab 0) 1232 ∗ ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 1280#64) 9456) ∗ _) ?_
    refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    refine Entails.trans (sepConj_mono_left _ (rejoin_ab0_1232 (ab 0))) ?_
    refine Entails.trans (by sep_perm)
      (run_b8_ok m sretPtr callPtr storesPtr w0 w1 w2 w3 w4 w5
        (SpeDetached6 m.Block w0 w1 w2 w3 w4 w5) (openatCap ∗ fsTreeOwn dqFs tree ∗ F)
        call st pa1 sa1 hpl_d hctx_d hrt hm hAbBnd hsret (by omega)
        (by
          refine Entails.trans ?_ (speAnyOwn_reattach6 m.Block (dst := ab 0 + 1232#64)
            (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4) (w5 := w5) h1232Bnd48)
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
        (Entails.trans (by sep_perm) (hEarlyRet hme pa1 sa1 (by omega) (by omega)))
        (Entails.trans (by sep_perm) (hEarlyTail hme pa1 sa1 (by omega) (by omega))))
  | some addrBs =>
    dsimp only [ResultNeg2AnyErrOwn]
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ pad, ⌜(ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 ∧ 24 ≤ 40 ∧ pad.length = 40 - 24⌝ ∗
        ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
        RustVecU8Own m.Block ((ab 0 + 1232#64) + 8#64) .full addrBs ∗
        ptsTo ((ab 0 + 1232#64) + BitVec.ofNat 64 (8 + 24)) .full pad) ∗ _) ?_
    refine sepExists_l fun tail16 => pure_l fun ⟨_, _, htail16⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own m.Block ((ab 0 + 1232#64) + 8#64) .full addrBs ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (rustVecU8Own_open_slice m.Block ((ab 0 + 1232#64) + 8#64) .full addrBs)) ?_
    refine sepExists_l fun aCap => sepExists_l fun aPtr =>
      pure_l fun ⟨_, haLe, ha63, haNe, haBnd, haSlBnd⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd, show resultOkNeg2Word = 0xfffffffffffffffe#64 from rfl]
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    simp only [show ((0xfffffffffffffffe#64 + 2#64) == 0#64) = true by decide, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    -- Forget `ab 0 + 1232..1280` into `ptsToUninit (ab 0 + 1232) 24 ∗ ptsToUninit (ab 0 + 1256) 24`
    have hForget48 : (ptsToU64 (ab 0 + 1232#64) .full 0xfffffffffffffffe#64 ∗
        ptsToU64 (ab 0 + 1240#64) .full (BitVec.ofNat 64 aCap) ∗
        ptsToU64 (ab 0 + 1248#64) .full aPtr ∗
        ptsToU64 (ab 0 + 1256#64) .full (BitVec.ofNat 64 addrBs.length) ∗
        ptsTo (ab 0 + 1264#64) .full tail16) ⊢
        |==> (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 24) := by
      refine Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 1232#64) 0xfffffffffffffffe#64)
        (sepConj_mono (bupd_forget_u64 (ab 0 + 1240#64) (BitVec.ofNat 64 aCap))
          (sepConj_mono (bupd_forget_u64 (ab 0 + 1248#64) aPtr)
            (sepConj_mono (bupd_forget_u64 (ab 0 + 1256#64) (BitVec.ofNat 64 addrBs.length))
              (bupd_forget_bytes (ab 0 + 1264#64) tail16 htail16))))) ?_
      refine Entails.trans (sepConj_mono_right _
        (Entails.trans (sepConj_mono_right _
          (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)))
          (bupd_merge _ _)))
        (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
      have hEq1 : ptsToUninit (ab 0 + 1232#64) 24 =
          ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 8 := by
        rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 16) (by decide),
            ptsToUninit_add (addr := (ab 0 + 1232#64) + 8#64) (m := 8) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hEq2 : ptsToUninit (ab 0 + 1256#64) 24 =
          ptsToUninit (ab 0 + 1256#64) 8 ∗ ptsToUninit (ab 0 + 1264#64) 16 := by
        rw [ptsToUninit_add (addr := ab 0 + 1256#64) (m := 8) (n := 16) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hEq1, hEq2]; sep_perm
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full 0xfffffffffffffffe#64 ∗
          ptsToU64 (ab 0 + 1240#64) .full (BitVec.ofNat 64 aCap) ∗
          ptsToU64 (ab 0 + 1248#64) .full aPtr ∗
          ptsToU64 (ab 0 + 1256#64) .full (BitVec.ofNat 64 addrBs.length) ∗
          ptsTo (ab 0 + 1264#64) .full tail16) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hForget48) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 1 (by decide) _) ?_
    -- Enter `B1`, call `from_utf8(aPtr, addrBs.length, sret := ab 0 + 1232)`.
    prog_enter; v5_ipm_do (repeat prog_pure)
    have hU8Ok := from_utf8_sym_ok (onExit := onExit) aPtr (ab 0 + 1232#64) .full addrBs hpl.hrm.runtime hrt
    refine Entails.trans ?_
      (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
        (sretPtr := ab 0 + 1232#64) (xs := [aPtr, BitVec.ofNat 64 addrBs.length])
        (abi := fromUtf8Spec aPtr (ab 0 + 1232#64) .full addrBs)
        2 2 2 (by dsimp only [fromUtf8Spec]; omega) hU8Ok (runSymAddr_2 pl) (by decide) rfl rfl
        (fun _ => rfl) (fun _ _ => rfl))
    dsimp only [fromUtf8Spec, runRegsOfSret, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    refine Entails.trans (by sep_perm : _ ⊢ (ptsTo aPtr .full addrBs ∗ ptsToUninit (ab 0 + 1232#64) 24) ∗ _) ?_
    refine sepConj_mono (pure_sepConj_intro_left
      ⟨rfl, rfl, rfl, haNe, haSlBnd, h1232Nz, h1232Al, by omega⟩ Entails.rfl)
      (AtomSep.sepImp_intro ?_)
    dsimp only [runWpOps]
    cases hutf : utf8Validate addrBs with
    | some errInfo =>
      have hme : resolveOwnAddress? tree.entries st.identityOwn = none := by
        simp [resolveOwnAddress?, hdg, hutf]
      refine Entails.trans (by sep_perm :
        _ ⊢ FromUtf8ResultOwn (ab 0 + 1232#64) aPtr addrBs.length (some errInfo) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_reclaim_u8_err (ab 0 + 1232#64) aPtr addrBs.length errInfo)) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
      v5_ipm_do (repeat (first | prog_pure | prog_load))
      dsimp only [wpOps]; prog_term
      -- Enter `B2`, check `aCap + 1 == 0` (false since `aCap < 2^63`) → `B3`!
      prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
      have haCapNeM1 : ((BitVec.ofNat 64 aCap + 1#64) == 0#64) = false := by
        refine beq_false_of_ne ?_; intro h
        have h2 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h2; omega
      simp only [haCapNeM1, Bool.false_eq_true, ↓reduceIte]
      -- Forget `ab 0 + 1232..1280` into `ab 0` and convert `aPtr` vec into `RawHeapBuf`.
      have hForgetU32 : (ptsToU32 (ab 0 + 1232#64) .full 1#32 ∗ ptsToUninit (ab 0 + 1232#64 + 4#64) 20 ∗
          ptsToUninit (ab 0 + 1256#64) 24) ⊢ |==> ptsToUninit (ab 0 + 1232#64) 48 := by
        refine Entails.trans (sepConj_mono_left _ (bupd_forget_bytes (ab 0 + 1232#64) (leBytes32 1#32) (n := 4) (by decide)))
          (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
        have hEq : ptsToUninit (ab 0 + 1232#64) 48 =
            ptsToUninit (ab 0 + 1232#64) 4 ∗ ptsToUninit (ab 0 + 1232#64 + 4#64) 20 ∗
            ptsToUninit (ab 0 + 1256#64) 24 := by
          rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 4) (n := 44) (by decide),
              ptsToUninit_add (addr := (ab 0 + 1232#64) + 4#64) (m := 20) (n := 24) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        exact Entails.of_eq hEq.symm
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsToU32 (ab 0 + 1232#64) .full 1#32 ∗ ptsToUninit (ab 0 + 1232#64 + 4#64) 20 ∗
            ptsToUninit (ab 0 + 1256#64) 24) ∗
          (ptsTo aPtr .full addrBs ∗ VecU8Tail m.Block aCap aPtr .full addrBs)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono hForgetU32
        (bupd_vecTail_to_raw m.Block aCap aPtr addrBs haLe haNe)) (bupd_merge _ _))) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 3 (by decide) _) ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0) 1232 ∗ ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 1280#64) 9456) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (rejoin_ab0_1232 (ab 0))) ?_
      -- Enter `B3`: call `__rust_no_alloc_shim_is_unstable_v2` (`sym=3`) then `__rust_alloc(14, 1)` (`sym=4`).
      prog_enter
      have hShimOk := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.hrm.runtime hrt
      refine Entails.trans ?_
        (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
          (xs := []) (abi := rustNoAllocShimSpec)
          3 3 0 (by dsimp only [rustNoAllocShimSpec]; omega) hShimOk (runSymAddr_3 pl) (by decide) rfl rfl
          (fun _ => rfl) (fun _ _ => rfl))
      dsimp only [rustNoAllocShimSpec]
      refine Entails.trans (Entails.of_eq (emp_sepConj _).symm)
        (sepConj_mono Entails.rfl (AtomSep.sepImp_intro ?_))
      dsimp only [runWpOps]
      refine Entails.trans (Entails.of_eq (AtomSep.sepConj_emp _)) ?_
      v5_ipm_do (repeat prog_pure)
      have hAllocOk := rust_alloc_in_runtime_ctx (onExit := onExit) m pa1 sa1 hpl.hrm.runtime hrt hm
      refine Entails.trans ?_
        (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
          (xs := [14#64, 1#64]) (abi := rdlAllocSpec m.Heap m.Block pa1 sa1 m.mallocStackNeed)
          4 4 2 (by dsimp only [rdlAllocSpec]; omega) hAllocOk (runSymAddr_4 pl) (by decide) rfl rfl
          (fun _ => rfl) (fun _ _ => rfl))
      dsimp only [rdlAllocSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa1 sa1 ∗ _) ?_
      have hPa14 : mallocPhysCost 14 ≤ pa1 :=
        Nat.le_sub_of_add_le' (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) hPhys)
      have hSa14 : mallocSlotsCost 14 ≤ sa1 :=
        Nat.le_sub_of_add_le' (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) hSlots)
      refine sepConj_mono (pure_sepConj_intro_left
        ⟨by decide, by decide, by decide, by decide, hPa14, hSa14⟩ Entails.rfl)
        (AtomSep.sepForall_intro fun bufPtr => AtomSep.sepImp_intro ?_)
      dsimp only [runWpOps]
      refine Entails.trans (by sep_perm :
        _ ⊢ ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + (14#64).toNat ≤ USER_VA_LIMIT ∧
              bufPtr.toNat + (14#64).toNat ≤ 2 ^ 64⌝ ∗ _) ?_
      refine AtomSep.pure_sepConj_elim_left fun ⟨hBufNe, _, _, hBufBnd⟩ => ?_
      simp only [show (14#64 : BitVec 64).toNat = 14 from rfl] at hBufBnd ⊢
      v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
      have hBufNe0 : (bufPtr == 0#64) = false := beq_false_of_ne hBufNe
      simp only [hBufNe0, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm)
        (run_b4_err14_ok m sretPtr callPtr storesPtr aPtr bufPtr aCap call st
          (pa1 - mallocPhysCost 14) (sa1 - mallocSlotsCost 14)
          (openatCap ∗ fsTreeOwn dqFs tree ∗ F)
          hpl_d hctx hrt hm hAbBnd hsret (by omega) ha63 hBufNe hBufBnd
          (Entails.trans (by sep_perm) (hEarlyRet hme (pa1 - mallocPhysCost 14) (sa1 - mallocSlotsCost 14)
            (Nat.le_refl _) (Nat.le_refl _)))
          (Entails.trans (by sep_perm) (hEarlyTail hme (pa1 - mallocPhysCost 14) (sa1 - mallocSlotsCost 14)
            (Nat.le_refl _) (Nat.le_refl _))))
    | none =>
      dsimp only [FromUtf8ResultOwn]
      rw [ptsToU64_eq_u32_pair (ab 0 + 1232#64) .full 0#64]
      simp only [BitVec.add_assoc, BitVec.reduceAdd,
        show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl,
        show (0#64 >>> 32 : BitVec 64).truncate 32 = 0#32 from rfl]
      v5_ipm_do (repeat (first | prog_pure | prog_load))
      dsimp only [wpOps]; prog_term
      -- Forget `ab 0 + 1232..1280` and rejoin `ptsToUninit (ab 0) 10736`.
      have hForgetU8Ok : (ptsToU32 (ab 0 + 1232#64) .full 0#32 ∗ ptsToU32 (ab 0 + 1236#64) .full 0#32 ∗
          ptsToU64 (ab 0 + 1240#64) .full aPtr ∗ ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 addrBs.length) ∗
          ptsToUninit (ab 0 + 1256#64) 24) ⊢ |==> ptsToUninit (ab 0 + 1232#64) 48 := by
        refine Entails.trans (sepConj_mono (bupd_forget_bytes (ab 0 + 1232#64) (leBytes32 0#32) (n := 4) (by decide))
          (sepConj_mono (bupd_forget_bytes (ab 0 + 1236#64) (leBytes32 0#32) (n := 4) (by decide))
            (sepConj_mono (bupd_forget_u64 (ab 0 + 1240#64) aPtr)
              (sepConj_mono (bupd_forget_u64 (ab 0 + 1248#64) (BitVec.ofNat 64 addrBs.length)) (bupd_intro _))))) ?_
        refine Entails.trans (sepConj_mono_right _
          (Entails.trans (sepConj_mono_right _
            (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)))
            (bupd_merge _ _)))
          (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
        have hEq : ptsToUninit (ab 0 + 1232#64) 48 =
            ptsToUninit (ab 0 + 1232#64) 4 ∗ ptsToUninit (ab 0 + 1236#64) 4 ∗
            ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 8 ∗
            ptsToUninit (ab 0 + 1256#64) 24 := by
          rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 4) (n := 44) (by decide),
              ptsToUninit_add (addr := (ab 0 + 1232#64) + 4#64) (m := 4) (n := 40) (by decide),
              ptsToUninit_add (addr := ((ab 0 + 1232#64) + 4#64) + 4#64) (m := 8) (n := 32) (by decide),
              ptsToUninit_add (addr := (((ab 0 + 1232#64) + 4#64) + 4#64) + 8#64) (m := 8) (n := 24) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        exact Entails.of_eq hEq.symm
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU32 (ab 0 + 1232#64) .full 0#32 ∗ ptsToU32 (ab 0 + 1236#64) .full 0#32 ∗
            ptsToU64 (ab 0 + 1240#64) .full aPtr ∗ ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 addrBs.length) ∗
            ptsToUninit (ab 0 + 1256#64) 24) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hForgetU8Ok) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 19 (by decide) _) ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0) 1232 ∗ ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 1280#64) 9456) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (rejoin_ab0_1232 (ab 0))) ?_
      -- Split `ab 0` to expose `464..480` and `5968..6000` for `libsignal_cli::address`.
      rw [split_ab0_464_5968 (ab 0)]
      -- Enter `B19`: call `libsignal_cli::address(ab 0 + 5968, aPtr, addrBs.length)`.
      prog_enter; v5_ipm_do (repeat prog_pure)
      have hAlloc40 : cliAddressAllocLen addrBs ≤ 40 := cliAddressAllocLen_le_40 addrBs
      have hAddrPhys : optAllocPhysCost (cliAddressAllocLen addrBs) ≤ pa1 := by
        have h1 := optAllocPhysCost_le_bound (req := cliAddressAllocLen addrBs) (bound := 40) hAlloc40
        dsimp only [pa1]; simp only [Nat.max_def] at hPhys; split_ifs at hPhys <;> omega
      have hAddrSlots : optAllocSlotsCost (cliAddressAllocLen addrBs) ≤ sa1 := by
        have h1 := optAllocSlotsCost_le_32 (cliAddressAllocLen addrBs)
        dsimp only [sa1]; simp only [Nat.max_def] at hSlots; split_ifs at hSlots <;> omega
      have hAddrPhysLe : optAllocPhysCost (cliAddressAllocLen addrBs) ≤ 1200040 := by
        have h1 := optAllocPhysCost_le_bound (req := cliAddressAllocLen addrBs) (bound := 40) hAlloc40
        omega
      have hAddrSlotsLe : optAllocSlotsCost (cliAddressAllocLen addrBs) ≤ 32 :=
        optAllocSlotsCost_le_32 (cliAddressAllocLen addrBs)
      have hAddrOk := deps.cli_address_ok (ab 0 + 5968#64) aPtr .full addrBs pa1 sa1
      refine Entails.trans ?_
        (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
          (xs := [ab 0 + 5968#64, aPtr, BitVec.ofNat 64 addrBs.length])
          (abi := cliAddressSpec m (ab 0 + 5968#64) aPtr .full addrBs pa1 sa1)
          9 5 3 (by dsimp only [cliAddressSpec]; omega) hAddrOk (runSymAddr_9 pl) (by decide)
          rfl rfl
          (fun _ => rfl) (fun _ _ => rfl))
      dsimp only [cliAddressSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 5968#64) 32 ∗ ptsTo aPtr .full addrBs ∗ m.Heap pa1 sa1) ∗ _) ?_
      refine sepConj_mono (pure_sepConj_intro_left
        ⟨rfl, rfl, rfl, Nat.lt_of_le_of_lt haLe ha63, h5968Bnd32, haSlBnd, hAddrPhys, hAddrSlots⟩ Entails.rfl)
        (AtomSep.sepImp_intro ?_)
      dsimp only [runWpOps]
      set pa2 := pa1 - optAllocPhysCost (cliAddressAllocLen addrBs)
      set sa2 := sa1 - optAllocSlotsCost (cliAddressAllocLen addrBs)
      -- Convert `aPtr` vec into `RawHeapBuf` now (we are done reading `addrBs`).
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo aPtr .full addrBs ∗ VecU8Tail m.Block aCap aPtr .full addrBs) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_vecTail_to_raw m.Block aCap aPtr addrBs haLe haNe)) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
      cases hpa : parseCliAddress uuidTryParse addrBs with
      | none =>
        have hme : resolveOwnAddress? tree.entries st.identityOwn = none := by
          simp [resolveOwnAddress?, hdg, hutf, hpa]
        refine Entails.trans (by sep_perm : _ ⊢ CliOptAddressOwn m.Block (ab 0 + 5968#64) .full none ∗ _) ?_
        dsimp only [CliOptAddressOwn]
        refine sepExists_l fun tail24 => pure_l fun ⟨_, hTail24⟩ => ?_
        simp only [show vecNoneNicheWord = 0xffffffffffffffff#64 from rfl]
        v5_ipm_do (repeat (first | prog_pure | prog_load))
        dsimp only [wpOps]; prog_term
        simp only [show ((0xffffffffffffffff#64 + 1#64) == 0#64) = true by decide, ↓reduceIte]
        -- Forget `ab 0 + 5968..6000` and rejoin `ptsToUninit (ab 0) 10736`.
        have hRejoinAll : (ptsToUninit (ab 0) 464 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
            ptsToUninit (ab 0 + 480#64) 5488 ∗ ptsToU64 (ab 0 + 5968#64) .full 0xffffffffffffffff#64 ∗
            ptsTo (ab 0 + 5968#64 + 8#64) .full tail24 ∗ ptsToUninit (ab 0 + 6000#64) 4736) ⊢
            |==> ptsToUninit (ab 0) 10736 := by
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToU64 (ab 0 + 5968#64) .full 0xffffffffffffffff#64 ∗
              ptsTo (ab 0 + 5968#64 + 8#64) .full tail24) ∗ _) ?_
          have hForg : (ptsToU64 (ab 0 + 5968#64) .full 0xffffffffffffffff#64 ∗
              ptsTo (ab 0 + 5968#64 + 8#64) .full tail24) ⊢
              |==> (ptsToUninit (ab 0 + 5968#64) 8 ∗ ptsToUninit (ab 0 + 5968#64 + 8#64) 24) :=
            Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 5968#64) 0xffffffffffffffff#64)
              (bupd_forget_bytes (ab 0 + 5968#64 + 8#64) tail24 hTail24)) (bupd_merge _ _)
          refine Entails.trans (sepConj_mono_left _ hForg)
            (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
          rw [split_ab0_464_5968 (ab 0)]
          have h32 : ptsToUninit (ab 0 + 5968#64) 32 =
              ptsToUninit (ab 0 + 5968#64) 8 ∗ ptsToUninit (ab 0 + 5968#64 + 8#64) 24 :=
            ptsToUninit_add (addr := ab 0 + 5968#64) (m := 8) (n := 24) (by decide)
          rw [h32]; sep_perm
        -- Enter `B50`: step `Op.undef`, check `aCap != 0`.
        prog_enter
        refine run_wpOps_undef fun vUndef hvTy1 => ?_
        v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
        have ha64 : aCap < 2 ^ 64 := Nat.lt_trans ha63 (by decide)
        by_cases ha0 : aCap = 0
        · subst ha0
          simp only [show (BitVec.ofNat 64 0 != 0#64) = false by decide,
            Bool.false_eq_true, ↓reduceIte, rawHeapBuf_zero]
          -- Enter `B51`: step `Op.undef`, jump to `B22`!
          prog_enter
          refine run_wpOps_undef fun vUndef2 hvTy => ?_
          cases vUndef2 with
          | int w lPtr =>
            cases w <;> simp [ProofLib.V4.Val.ty] at hvTy
            dsimp only [wpOps]; prog_term
            refine Entails.trans (by sep_perm :
              _ ⊢ (ptsToUninit (ab 0) 464 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
                  ptsToUninit (ab 0 + 480#64) 5488 ∗ ptsToU64 (ab 0 + 5968#64) .full 0xffffffffffffffff#64 ∗
                  ptsTo (ab 0 + 5968#64 + 8#64) .full tail24 ∗ ptsToUninit (ab 0 + 6000#64) 4736) ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ hRejoinAll) ?_
            refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 22 (by decide) _) ?_
            exact Entails.trans (by sep_perm)
              (hNone hme lPtr pa2 sa2 (by omega) (by omega))
          | _ => simp [ProofLib.V4.Val.ty] at hvTy
        · have hNe : (BitVec.ofNat 64 aCap != 0#64) = true := by
            simp only [bne_iff_ne]; intro h
            have hNat := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha64] at hNat; exact ha0 hNat
          simp only [hNe, ↓reduceIte]
          -- Enter `B21`: dealloc `aPtr`, jump to `B22`!
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToUninit (ab 0) 464 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
                ptsToUninit (ab 0 + 480#64) 5488 ∗ ptsToU64 (ab 0 + 5968#64) .full 0xffffffffffffffff#64 ∗
                ptsTo (ab 0 + 5968#64 + 8#64) .full tail24 ∗ ptsToUninit (ab 0 + 6000#64) 4736) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ hRejoinAll) ?_
          refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 21 (by decide) _) ?_
          refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block aCap aPtr ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (rawHeapBuf_ne_zero m.Block aPtr ha0))) ?_
          refine pure_l fun _ => ?_
          prog_enter; v5_ipm_do (repeat prog_pure)
          refine Entails.trans (by sep_perm :
            _ ⊢ ptsToUninit aPtr aCap ∗ m.Block aPtr aCap ∗ m.Heap pa2 sa2 ∗ _) ?_
          refine run_call_dealloc m aPtr aCap pa2 sa2 _ hpl_d hrt hm (by omega) haNe rfl ?_
          dsimp only [runWpOps, wpOps]; prog_term
          cases vUndef with
          | int w lPtr =>
            cases w <;> simp [ProofLib.V4.Val.ty] at hvTy1
            exact Entails.trans (by sep_perm)
              (hNone hme lPtr pa2 sa2 (by omega) (by omega))
          | _ =>
            simp [ProofLib.V4.Val.ty] at hvTy1
      | some p =>
        rcases p with ⟨lName, lDev⟩
        have hme : resolveOwnAddress? tree.entries st.identityOwn = some (lName, lDev) := by
          simp [resolveOwnAddress?, hdg, hutf, hpa]
        dsimp only [CliOptAddressOwn]
        refine Entails.trans (by sep_perm : _ ⊢ CliAddressOwn m.Block (ab 0 + 5968#64) .full lName lDev ∗ _) ?_
        dsimp only [CliAddressOwn]
        refine sepExists_l fun padMe7 => pure_l fun ⟨_, hpadMe7⟩ => ?_
        refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own m.Block (ab 0 + 5968#64) .full lName ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (rustVecU8Own_open_slice m.Block (ab 0 + 5968#64) .full lName)) ?_
        refine sepExists_l fun lCap => sepExists_l fun lPtr =>
          pure_l fun ⟨_, hlLe, hl63, hlNe, hlBnd, _⟩ => ?_
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        v5_ipm_do (repeat (first | prog_pure | prog_load))
        dsimp only [wpOps]; prog_term
        have hlCapNeM1 : ((BitVec.ofNat 64 lCap + 1#64) == 0#64) = false := by
          refine beq_false_of_ne ?_; intro h
          have h2 := congrArg BitVec.toNat h
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h2; omega
        simp only [hlCapNeM1, Bool.false_eq_true, ↓reduceIte]
        -- Join `ab 0 + 5984..6000` into a single 16-byte `ptsTo` so `B20`'s `.load .w128` succeeds!
        have hTail16Len : (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7).length = 16 := by
          simp [leBytes64, hpadMe7]
        have hJoinTail : (ptsToU64 (ab 0 + 5984#64) .full (BitVec.ofNat 64 lName.length) ∗
            ptsToU8 (ab 0 + 5992#64) .full lDev ∗ ptsTo (ab 0 + 5993#64) .full padMe7) ⊢
            ptsTo (ab 0 + 5984#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) := by
          dsimp only [ptsToU64, ptsToU8]
          have h1 := ptsTo_append (addr := ab 0 + 5984#64) (dq := .full)
            (bs1 := leBytes64 (BitVec.ofNat 64 lName.length)) (bs2 := [lDev]) (by simp [leBytes64])
          have h2 := ptsTo_append (addr := ab 0 + 5984#64) (dq := .full)
            (bs1 := leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev]) (bs2 := padMe7) (by simp [leBytes64, hpadMe7])
          simp only [List.length_append, List.length_singleton, AtomSep.byteLen_leBytes64,
            BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
          rw [h2, h1]; sep_perm
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU64 (ab 0 + 5984#64) .full (BitVec.ofNat 64 lName.length) ∗
              ptsToU8 (ab 0 + 5992#64) .full lDev ∗ ptsTo (ab 0 + 5993#64) .full padMe7) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ hJoinTail) ?_
        have hTailW128 :
            leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) 0) =
              leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7 :=
          leBytes128_word128_exact hTail16Len
        rw [← hTailW128]
        -- Enter `B20`: load `qTail` (w128) at 5984, load `lPtr` at 5976, store `qTail` at 464, check `aCap == 0`!
        prog_enter
        v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
        dsimp only [ProofLib.V4.Val.encodeLE, wpOps]; prog_term
        rw [hTailW128]
        -- Forget `ab 0 + 5968..6000` and merge into `ptsToUninit (ab 0 + 480) 10256`.
        have hForget5968 : (ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 lCap) ∗
            ptsToU64 (ab 0 + 5976#64) .full lPtr ∗
            ptsTo (ab 0 + 5984#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7)) ⊢
            |==> ptsToUninit (ab 0 + 5968#64) 32 := by
          refine Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 5968#64) (BitVec.ofNat 64 lCap))
            (sepConj_mono (bupd_forget_u64 (ab 0 + 5976#64) lPtr)
              (bupd_forget_bytes (ab 0 + 5984#64) _ hTail16Len))) ?_
          refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _))
            (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
          have hEq : ptsToUninit (ab 0 + 5968#64) 32 =
              ptsToUninit (ab 0 + 5968#64) 8 ∗ ptsToUninit (ab 0 + 5976#64) 8 ∗ ptsToUninit (ab 0 + 5984#64) 16 := by
            rw [ptsToUninit_add (addr := ab 0 + 5968#64) (m := 8) (n := 24) (by decide),
                ptsToUninit_add (addr := (ab 0 + 5968#64) + 8#64) (m := 8) (n := 16) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          exact Entails.of_eq hEq.symm
        have ha64 : aCap < 2 ^ 64 := Nat.lt_trans ha63 (by decide)
        by_cases ha0 : aCap = 0
        · subst ha0
          simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte, rawHeapBuf_zero]
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 lCap) ∗
                ptsToU64 (ab 0 + 5976#64) .full lPtr ∗
                ptsTo (ab 0 + 5984#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7)) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ hForget5968) ?_
          refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 22 (by decide) _) ?_
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToUninit (ab 0 + 480#64) 5488 ∗ ptsToUninit (ab 0 + 5968#64) 32 ∗ ptsToUninit (ab 0 + 6000#64) 4736) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (rejoin_ab0_480_5968 (ab 0))) ?_
          exact Entails.trans (by sep_perm)
            (hSome lName lDev hme lCap lPtr padMe7 pa2 sa2 hlLe hl63 hlNe hlBnd hpadMe7 (by omega) (by omega))
        · have hNe : (BitVec.ofNat 64 aCap == 0#64) = false := by
            refine beq_false_of_ne ?_; intro h
            have hNat := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha64] at hNat; exact ha0 hNat
          simp only [hNe, Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 lCap) ∗
                ptsToU64 (ab 0 + 5976#64) .full lPtr ∗
                ptsTo (ab 0 + 5984#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7)) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ hForget5968) ?_
          refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 21 (by decide) _) ?_
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToUninit (ab 0 + 480#64) 5488 ∗ ptsToUninit (ab 0 + 5968#64) 32 ∗ ptsToUninit (ab 0 + 6000#64) 4736) ∗
              RawHeapBuf m.Block aCap aPtr ∗ _) ?_
          refine Entails.trans (sepConj_mono (rejoin_ab0_480_5968 (ab 0))
            (sepConj_mono_left _ (Entails.of_eq (rawHeapBuf_ne_zero m.Block aPtr ha0)))) ?_
          refine Entails.trans (by sep_perm :
            _ ⊢ (⌜aPtr ≠ 0#64⌝ ∗ ptsToUninit aPtr aCap ∗ m.Block aPtr aCap) ∗ _) ?_
          refine pure_l fun _ => ?_
          prog_enter; v5_ipm_do (repeat prog_pure)
          refine Entails.trans (by sep_perm :
            _ ⊢ ptsToUninit aPtr aCap ∗ m.Block aPtr aCap ∗ m.Heap pa2 sa2 ∗ _) ?_
          refine run_call_dealloc m aPtr aCap pa2 sa2 _ hpl_d hrt hm (by omega) haNe rfl ?_
          dsimp only [runWpOps, wpOps]; prog_term
          exact Entails.trans (by sep_perm)
            (hSome lName lDev hme lCap lPtr padMe7 pa2 sa2 hlLe hl63 hlNe hlBnd hpadMe7 (by omega) (by omega))

/-- Entry prologue of `libsignal_cli::run` for `Call::Keygen` (`B0 → B1 → B19 → B50 → B51 → B22 → B23 → B24`),
parametrized by a custom `Dir::get` contract returning `Ok(0, 1, 0)` (missing `me.txt`) and an empty
`libsignal_cli::address` contract returning `None`, so `MainRunKeygenTop` works over `DeserHeap0`. -/
theorem run_b0_keygen_entry_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr callPtr storesPtr inPtr : BitVec 64)
    (inLen : Nat) (meName : List (BitVec 8)) (meDev : BitVec 8) (n : BitVec 32)
    (dirPre dirPost F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hAb : RunAbOk maxCallee ab)
    (hDirStk : Nat) (hDirStkLe : hDirStk ≤ maxCallee)
    (hDirOk : AbiCallOk onExit (pl.atomAddr LibsignalBinary.Generated.Cli.rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id) ctx
      { stackNeed := hDirStk
        pre := fun rb =>
          ⌜rb.x0 = ab 0 + 1232#64 ∧ rb.x1 = storesPtr ∧
            rb.x2 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id ∧ rb.x3 = 7#64 ∧
            (ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 ∧
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id).toNat + 7 ≤ 2 ^ 64⌝ ∗
          ptsToUninit (ab 0 + 1232#64) 48 ∗
          ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded addressFileBytes ∗
          dirPre
        post := fun _ _ =>
          ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
          ptsToU64 (ab 0 + 1240#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 1248#64) .full 1#64 ∗
          ptsToU64 (ab 0 + 1256#64) .full 0#64 ∗
          ptsToUninit (ab 0 + 1264#64) 16 ∗
          ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded addressFileBytes ∗
          dirPost })
    (hAddrStk : Nat) (hAddrStkLe : hAddrStk ≤ maxCallee)
    (hAddrEmptyOk : AbiCallOk onExit (pl.atomAddr LibsignalBinary.Generated.Cli.rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom.id) ctx
      { stackNeed := hAddrStk
        pre := fun rb =>
          ⌜rb.x0 = ab 0 + 5968#64 ∧ rb.x1 = 1#64 ∧ rb.x2 = 0#64 ∧
            (ab 0 + 5968#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsToUninit (ab 0 + 5968#64) 32
        post := fun _ _ =>
          ptsToU64 (ab 0 + 5968#64) .full vecNoneNicheWord ∗ ptsToUninit (ab 0 + 5976#64) 24 })
    (hB24 : ∀ (lPtr : BitVec 64),
      (ctx ∗ ptsToUninit (ab 0) 10736 ∗ dirPost ∗
        CliCallOwn block callPtr .full (.keygen meName meDev n) ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 24
          [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 vecNoneNicheWord,
           Val.int .w64 callPtr, Val.int .w64 (ab 0 + 5968#64), Val.int .w64 (ab 0 + 10736#64),
           Val.int .w64 lPtr]) :
    (ctx ∗ ptsToUninit (ab 0) 10736 ∗ dirPre ∗
      CliCallOwn block callPtr .full (.keygen meName meDev n) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 0
        [Val.int .w64 sretPtr, Val.int .w64 callPtr, Val.int .w64 storesPtr,
         Val.int .w64 inPtr, Val.int .w64 (BitVec.ofNat 64 inLen)] := by
  have hAbMin : maxCallee ≤ (ab 0).toNat := hAb.2.1
  have hAbAl : (ab 0).toNat % 16 = 0 := hAb.2.2.1
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have h1232Nz : ab 0 + 1232#64 ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add, show (1232#64 : BitVec 64).toNat = 1232 from rfl,
        show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)] at this; omega
  have h1232Al : (ab 0 + 1232#64).toNat % 8 = 0 := by
    have hmod : ((ab 0).toNat + 1232) % 2 ^ 64 = (ab 0).toNat + 1232 := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add, show (1232#64 : BitVec 64).toNat = 1232 from rfl, hmod]; omega
  have h1232Bnd48 : (ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1232#64 : BitVec 64).toNat = 1232 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have h5968Bnd32 : (ab 0 + 5968#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (5968#64 : BitVec 64).toNat = 5968 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hro54 := extract_ro_pts_bnd (hrm_ro_54 hctx)
  refine Entails.trans (sepConj_mono_left _ (pers_pair Entails.rfl hro54)) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id).toNat +
        lanon_003f00a79e91920624d59726495b7b90_54Atom.bytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded
        lanon_003f00a79e91920624d59726495b7b90_54Atom.bytes) ∗ _) ?_
  refine pure_l fun h54Bnd => ?_
  rw [show lanon_003f00a79e91920624d59726495b7b90_54Atom.bytes = addressFileBytes from rfl] at h54Bnd ⊢
  rw [carve_ab0_b0 (ab 0)]
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (prog_steps 26)
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 1224 ∗
        ptsToUninit (ab 0 + 1280#64) 1264 ∗ ptsToU64 (ab 0 + 2544#64) .full 0#64 ∗
        ptsToUninit (ab 0 + 2552#64) 4088 ∗ ptsToU64 (ab 0 + 6640#64) .full 0#64 ∗
        ptsToUninit (ab 0 + 6648#64) 4088) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_rejoin_b0_probes (ab 0))) ?_
  refine @bupd_elim_l _ _ _ (run_wpOps_elimBupd_call (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 1) (cc := 1) (argVars := _) (rest := _) (env := _) (k := _) (by decide)) ?_
  refine Entails.trans ?_
    (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := [ab 0 + 1232#64, storesPtr, pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id, 7#64])
      1 1 4 hDirStkLe hDirOk (runSymAddr_1 pl) (by decide)
      (by simp only [ProofLib.V4.envGetList, List.map, ProofLib.V4.envGet, runArch_symAddr_eq, runSymAddr_0]; rfl) rfl
      (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 48 ∗
        ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded addressFileBytes ∗
        dirPre) ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, h1232Bnd48, by simpa [addressFileBytes] using h54Bnd⟩ Entails.rfl)
    (AtomSep.sepImp_intro ?_)
  dsimp only [runWpOps]
  -- Drop `"me.txt"`, step rest of `B0` → `B1`.
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded addressFileBytes ∗ _) ?_
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  simp only [show resultOkNeg2Word = 0xfffffffffffffffe#64 from rfl]
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  simp only [show ((0xfffffffffffffffe#64 + 2#64) == 0#64) = true by decide, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  have hForget48 : (ptsToU64 (ab 0 + 1232#64) .full 0xfffffffffffffffe#64 ∗
      ptsToU64 (ab 0 + 1240#64) .full 0#64 ∗ ptsToU64 (ab 0 + 1248#64) .full 1#64 ∗
      ptsToU64 (ab 0 + 1256#64) .full 0#64 ∗ ptsToUninit (ab 0 + 1264#64) 16) ⊢
      |==> (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 24) := by
    refine Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 1232#64) 0xfffffffffffffffe#64)
      (sepConj_mono (bupd_forget_u64 (ab 0 + 1240#64) 0#64)
        (sepConj_mono (bupd_forget_u64 (ab 0 + 1248#64) 1#64)
          (sepConj_mono (bupd_forget_u64 (ab 0 + 1256#64) 0#64) (bupd_intro _))))) ?_
    refine Entails.trans (sepConj_mono_right _
      (Entails.trans (sepConj_mono_right _
        (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)))
        (bupd_merge _ _)))
      (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
    have hEq1 : ptsToUninit (ab 0 + 1232#64) 24 =
        ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 8 := by
      rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 16) (by decide),
          ptsToUninit_add (addr := (ab 0 + 1232#64) + 8#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hEq2 : ptsToUninit (ab 0 + 1256#64) 24 =
        ptsToUninit (ab 0 + 1256#64) 8 ∗ ptsToUninit (ab 0 + 1264#64) 16 := by
      rw [ptsToUninit_add (addr := ab 0 + 1256#64) (m := 8) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hEq1, hEq2]; sep_perm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full 0xfffffffffffffffe#64 ∗
        ptsToU64 (ab 0 + 1240#64) .full 0#64 ∗ ptsToU64 (ab 0 + 1248#64) .full 1#64 ∗
        ptsToU64 (ab 0 + 1256#64) .full 0#64 ∗ ptsToUninit (ab 0 + 1264#64) 16) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hForget48) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 1 (by decide) _) ?_
  -- Enter `B1`: call `from_utf8(1, 0, ab 0 + 1232)`.
  prog_enter; v5_ipm_do (repeat prog_pure)
  have hU8Ok := from_utf8_sym_ok (onExit := onExit) 1#64 (ab 0 + 1232#64) .full [] hpl.hrm.runtime hrt
  refine Entails.trans ?_
    (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (sretPtr := ab 0 + 1232#64) (xs := [1#64, 0#64])
      (abi := fromUtf8Spec 1#64 (ab 0 + 1232#64) .full [])
      2 2 2 (by dsimp only [fromUtf8Spec]; omega) hU8Ok (runSymAddr_2 pl) (by decide) rfl rfl
      (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [fromUtf8Spec, runRegsOfSret, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  have hAddNil : ptsToUninit (ab 0 + 1232#64) 24 ⊢ ptsTo 1#64 .full [] ∗ ptsToUninit (ab 0 + 1232#64) 24 := by
    rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 1232#64) 24 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hAddNil) ?_
  refine sepConj_mono (pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, by decide, by decide, h1232Nz, h1232Al, by omega⟩ Entails.rfl)
    (AtomSep.sepImp_intro ?_)
  dsimp only [runWpOps]
  have hDropNil : ptsTo 1#64 .full [] ∗ FromUtf8ResultOwn (ab 0 + 1232#64) 1#64 0 (utf8Validate []) ⊢
      ptsToU32 (ab 0 + 1232#64) .full 0#32 ∗ ptsToU32 (ab 0 + 1236#64) .full 0#32 ∗
      ptsToU64 (ab 0 + 1240#64) .full 1#64 ∗ ptsToU64 (ab 0 + 1248#64) .full 0#64 := by
    rw [ptsTo_nil, emp_sepConj,
      show utf8Validate [] = none by simp [utf8Validate, LibsignalBinary.Proofs.Runtime.Defs.utf8ValidateAux]]
    dsimp only [FromUtf8ResultOwn]
    rw [ptsToU64_eq_u32_pair (ab 0 + 1232#64) .full 0#64]
    simp only [BitVec.add_assoc, BitVec.reduceAdd,
      show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl,
      show (0#64 >>> 32 : BitVec 64).truncate 32 = 0#32 from rfl, sepConj_assoc]
    exact Entails.rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo 1#64 .full [] ∗ FromUtf8ResultOwn (ab 0 + 1232#64) 1#64 0 (utf8Validate [])) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hDropNil) ?_
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  have hForgetU8Ok : (ptsToU32 (ab 0 + 1232#64) .full 0#32 ∗ ptsToU32 (ab 0 + 1236#64) .full 0#32 ∗
      ptsToU64 (ab 0 + 1240#64) .full 1#64 ∗ ptsToU64 (ab 0 + 1248#64) .full 0#64 ∗
      ptsToUninit (ab 0 + 1256#64) 24) ⊢ |==> ptsToUninit (ab 0 + 1232#64) 48 := by
    refine Entails.trans (sepConj_mono (bupd_forget_bytes (ab 0 + 1232#64) (leBytes32 0#32) (n := 4) (by decide))
      (sepConj_mono (bupd_forget_bytes (ab 0 + 1236#64) (leBytes32 0#32) (n := 4) (by decide))
        (sepConj_mono (bupd_forget_u64 (ab 0 + 1240#64) 1#64)
          (sepConj_mono (bupd_forget_u64 (ab 0 + 1248#64) 0#64) (bupd_intro _))))) ?_
    refine Entails.trans (sepConj_mono_right _
      (Entails.trans (sepConj_mono_right _
        (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)))
        (bupd_merge _ _)))
      (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
    have hEq : ptsToUninit (ab 0 + 1232#64) 48 =
        ptsToUninit (ab 0 + 1232#64) 4 ∗ ptsToUninit (ab 0 + 1236#64) 4 ∗
        ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 8 ∗
        ptsToUninit (ab 0 + 1256#64) 24 := by
      rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 4) (n := 44) (by decide),
          ptsToUninit_add (addr := (ab 0 + 1232#64) + 4#64) (m := 4) (n := 40) (by decide),
          ptsToUninit_add (addr := ((ab 0 + 1232#64) + 4#64) + 4#64) (m := 8) (n := 32) (by decide),
          ptsToUninit_add (addr := (((ab 0 + 1232#64) + 4#64) + 4#64) + 8#64) (m := 8) (n := 24) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq hEq.symm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU32 (ab 0 + 1232#64) .full 0#32 ∗ ptsToU32 (ab 0 + 1236#64) .full 0#32 ∗
        ptsToU64 (ab 0 + 1240#64) .full 1#64 ∗ ptsToU64 (ab 0 + 1248#64) .full 0#64 ∗
        ptsToUninit (ab 0 + 1256#64) 24) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hForgetU8Ok) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 19 (by decide) _) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0) 1232 ∗ ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 1280#64) 9456) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (rejoin_ab0_1232 (ab 0))) ?_
  rw [ptsToUninit_add (addr := ab 0) (m := 5968) (n := 4768) (by decide),
      ptsToUninit_add (addr := ab 0 + 5968#64) (m := 32) (n := 4736) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Enter `B19`: call `cli_address_empty` (`sym=9, cc=5`).
  prog_enter; v5_ipm_do (repeat prog_pure)
  refine Entails.trans ?_
    (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := [ab 0 + 5968#64, 1#64, 0#64])
      9 5 3 hAddrStkLe hAddrEmptyOk (runSymAddr_9 pl) (by decide)
      rfl rfl
      (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 5968#64) 32 ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left ⟨rfl, rfl, rfl, h5968Bnd32⟩ Entails.rfl)
    (AtomSep.sepImp_intro ?_)
  dsimp only [runWpOps]
  simp only [show vecNoneNicheWord = 0xffffffffffffffff#64 from rfl]
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  simp only [show ((0xffffffffffffffff#64 + 1#64) == 0#64) = true by decide, ↓reduceIte]
  -- Enter `B50` → `B51` → `B22` → `B23` → `B24`!
  prog_enter
  refine run_wpOps_undef fun _ _ => ?_
  v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
  prog_enter
  refine run_wpOps_undef fun vUndef2 hvTy => ?_
  cases vUndef2 with
  | int w lPtr =>
    cases w <;> simp [ProofLib.V4.Val.ty] at hvTy
    dsimp only [wpOps]; prog_term
    have hForget5968 : (ptsToU64 (ab 0 + 5968#64) .full 0xffffffffffffffff#64 ∗
        ptsToUninit (ab 0 + 5976#64) 24) ⊢ |==> ptsToUninit (ab 0 + 5968#64) 32 := by
      refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64 (ab 0 + 5968#64) 0xffffffffffffffff#64))
        (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
      have hEq := ptsToUninit_add (addr := ab 0 + 5968#64) (m := 8) (n := 24) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hEq
      exact Entails.of_eq hEq.symm
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 5968#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (ab 0 + 5976#64) 24) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hForget5968) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 22 (by decide) _) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0) 5968 ∗ ptsToUninit (ab 0 + 5968#64) 32 ∗ ptsToUninit (ab 0 + 6000#64) 4736) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (rejoin_ab0_5968 (ab 0))) ?_
    refine Entails.trans (by sep_perm)
      (run_b22_dispatch_keygen_ok block storesPtr sretPtr vecNoneNicheWord callPtr inPtr
        (BitVec.ofNat 64 inLen) lPtr meName meDev n _ ?_)
    exact Entails.trans (by sep_perm) (hB24 lPtr)
  | _ => simp [ProofLib.V4.Val.ty] at hvTy

end LibsignalBinary.Proofs.Cli.MainRun1
