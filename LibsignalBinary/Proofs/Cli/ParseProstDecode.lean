/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstDecode1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.LibsignalSignalMessage
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.ParseProstVarint1
import LibsignalBinary.Proofs.Cli.ParseProstVarint
import LibsignalBinary.Proofs.Cli.ParseProstSkip1
import LibsignalBinary.Proofs.Cli.ParseProstSkip
import LibsignalBinary.Proofs.Cli.ParseProstBytes1
import LibsignalBinary.Proofs.Cli.ParseProstBytes
import LibsignalBinary.Proofs.Cli.StoresDrop1

/-!
# `SignedPreKeyRecordStructure::decode` & `decode_kyber_pre_key` (`Cli.ParseProstDecode`)

Proves `0-sorry` `signed_pre_key_decode_atom_ok` (`206i`), `decode_kyber_pre_key_full_atom_ok`,
and `decode_kyber_pre_key_nonempty_atom_ok` (`33i`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseProstDecode

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_elim
  pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add bupd_frame_l bupd_frame_r
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
)
open CryptoVerification.LibsignalProtoCodec (
  WireType recursionLimit decodeVarint decodeKey skipField mergeBytes mergeUint32
)
open CryptoVerification.RecordCodecs (
  decodeFieldsLoop skipUnknown le64 mergeFixed64 SignedPreKeyRecordStructure KyberPreKeyRecord
)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  UninitSegments listNatSum ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord prostStackBytes prostStackEntryBytes
  RustVecU8Own ProstStackEntry ProstStackBufOwn ProstKindNonOwning
  ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn
  SignalProtocolErrorValOwn SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProstPushBudgetOk ProstGrowBudgetOk prostPushCapAfter prostPushPhysAfter prostPushSlotsAfter
  prostGrowPhysAfter prostGrowSlotsAfter prostRawVecGrowOneCap
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  CliParsePlacement CliParseLoadedCtx CliParseExtDeps
  SignedPreKeyRecordStructureOwn SignedPreKeyDecodeResultOwn KyberPreKeyResultOwn
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (
  CliProstBufCursorOwn CliProstDecodeErr0Own
  cliProstDecodeErr0Own_of_inner cliProstDecodeErr0Own_peek_nz
  cliProstDecodeVarintSpec_frameX16 cliProstDecodeVarintSpec_frameX30
  prostKindNonOwning_of_word ptsToU64_pair_eq reaches_perm_from_2nd
  bv64_ofNat_sub cursor_advance_bound decodeVarintAux_suffix
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint (cli_prost_decode_varint_atom_ok)
open LibsignalBinary.Proofs.Cli.ParseProstSkip1 (
  cliProstSkipFieldSpec_frameX16 cliProstSkipFieldSpec_frameX30
  drop_chain suffix_of_drop_k skipField_some_suffix ptsTo_split_at_drop
  wireType_ofNat_of_lt6 wireType_ofNat_of_ge6 key_and7_toNat key_hi32_iff
)
open LibsignalBinary.Proofs.Cli.ParseProstSkip (cli_prost_skip_field_atom_ok)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (
  bytesMergeStepPhys cliBytesMergeSubStack
  cliProstBytesMergeSpec_frameX16 cliProstBytesMergeSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ParseProstBytes (cli_prost_bytes_merge_atom_ok)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement cliDropGlueDecodeErrorAtom
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_forget_ptsTo reaches_merge_uninit
  reaches_forget_vecHdr24 reaches_forget_niche_tail reaches_finish_tail_dealloc
  dropGlueDecodeErrorBoxSpec dropGlueDecodeErrorBoxSpec_frameX16
  dropGlueDecodeErrorBoxSpec_frameX30 ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DECODE_SPK_PHYS DECODE_SPK_SLOTS spkDecodeSteps decodeKyberPreKeySpec
)
open LibsignalBinary.Proofs.Cli.ParseProstDecode1a (
  cliSignedPreKeyDecodeAtom cliDecodeKyberPreKeyAtom
  spkDecodeSubStack spkDecodeSubStack_bounds spkLoopPhys spkLoopSlots
  spkLoop_le_decodeSpk spkBytesMergeStepPhys_le_two_ioStep
  signedPreKeyDecodeSpec signedPreKeyDecodeSpec_frameX16 signedPreKeyDecodeSpec_frameX30
  decodeKyberPreKeyFullSpec decodeKyberPreKeyFullSpec_eq_of_nonempty
  leBytes64_le64 mergeBytes_some_suffix
  spk_decodeLoop_step_key_none spk_decodeLoop_step_merge_none spk_decodeLoop_step_ok
  spk_decodeSteps_pos spk_decodeSteps_step_ok
)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_5Atom
  lanon_003f00a79e91920624d59726495b7b90_6Atom
  lanon_003f00a79e91920624d59726495b7b90_10Atom
)

attribute [local simp]
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  cliProstDecodeVarintSpec_frameX16 cliProstDecodeVarintSpec_frameX30
  cliProstSkipFieldSpec_frameX16 cliProstSkipFieldSpec_frameX30
  cliProstBytesMergeSpec_frameX16 cliProstBytesMergeSpec_frameX30
  signedPreKeyDecodeSpec_frameX16 signedPreKeyDecodeSpec_frameX30
  dropGlueDecodeErrorBoxSpec_frameX16 dropGlueDecodeErrorBoxSpec_frameX30

attribute [local irreducible] spkDecodeSubStack cliBytesMergeSubStack

/-! ## 1. Segment, Packaging, & Frame-Invariant Helpers -/

private theorem reaches_apply_sub {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (hsub : A ⊢ B) (hpull : P ⊢ A ∗ R)
    (hk : Reaches onExit pc (B ∗ R) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hpull (sepConj_mono_left R hsub)) hk

local macro "split_seg" base:term:max ns:term:max : tactic =>
  `(tactic| (have hseg := ptsToUninit_eq_segments (base := $base) $ns (by decide)
             dsimp only [UninitSegments, listNatSum] at hseg
             simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
             rw [hseg]))

local macro "merge_seg" base:term:max ns:term:max : tactic =>
  `(tactic| (have hseg := ptsToUninit_eq_segments (base := $base) $ns (by decide)
             dsimp only [UninitSegments, listNatSum] at hseg
             simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
             refine reaches_apply_sub (Entails.of_eq hseg.symm) (by sep_frame; exact Entails.rfl) ?_))

private class PullCtxRegs (ctx : SepProp) (P : SepProp)
    (r : outParam AtomSep.MachineRegs) (Out : outParam SepProp) : Prop where
  entails : P ⊢ ctx ∗ regsOwn r ∗ Out

private instance (priority := 100) (ctx : SepProp) (r : AtomSep.MachineRegs) (rest : SepProp) :
    PullCtxRegs ctx (ctx ∗ regsOwn r ∗ rest) r rest := ⟨Entails.rfl⟩

private instance (priority := 50) {ctx B Out : SepProp} {r : AtomSep.MachineRegs}
    [inst : PullCtxRegs ctx B r Out] (A : SepProp) :
    PullCtxRegs ctx (A ∗ B) r (A ∗ Out) :=
  ⟨(sepConj_mono_right A inst.entails).trans (by sep_perm)⟩

private theorem reaches_pull_ctx_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (ctx : SepProp) {P Out : SepProp} {r : AtomSep.MachineRegs} [inst : PullCtxRegs ctx P r Out]
    {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ Out) post) : Reaches onExit pc P post :=
  Reaches.mono_pre inst.entails h

private theorem reaches_forget_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    {post : BitVec 64 → SepProp} (hlen : bs.length = n) (hextract : P ⊢ ptsTo addr .full bs ∗ F)
    (hk : Reaches onExit pc (ptsToUninit addr n ∗ F) post) : Reaches onExit pc P post := by
  rw [← hlen] at hk
  exact Reaches.mono_pre hextract
    (Reaches.bupd_left
      (Entails.trans (sepConj_mono_left F (ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ F)) hk)

local macro "forget_pts" addr:term:max bs:term:max n:term:max hlen:term:max : tactic =>
  `(tactic| refine reaches_forget_any $addr $bs $n $hlen (by sep_frame; exact Entails.rfl) ?_)

private theorem spk_reaches_materialize_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp} (addr : BitVec 64) (n : Nat)
    {post : BitVec 64 → SepProp}
    (hextract : rest ⊢ ptsToUninit addr n ∗ F)
    (hk : ∀ bs : List (BitVec 8), bs.length = n →
      Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsTo addr .full bs ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (show ctx ∗ regsOwn r ∗ rest ⊢ ptsToUninit addr n ∗ (ctx ∗ regsOwn r ∗ F) by
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hextract)) (by sep_perm)) ?_
  exact Reaches.materialize_uninit addr n fun bs hbs => Reaches.mono_pre (by sep_perm) (hk bs hbs)

private theorem pack_ptsTo_u64_tail (p w : BitVec 64) (tail : List (BitVec 8))
    (ht : tail.length ≤ 2 ^ 64 - 8) :
    (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full tail) =
      ptsTo p .full (leBytes64 w ++ tail) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w) (bs2 := tail)
    (by simp only [AtomSep.length_leBytes64]; omega)
  rw [show (leBytes64 w).length = 8 by simp] at h
  exact h.symm

private theorem pack_kind_u64_u8_u8_tail (p w : BitVec 64) (b0 b1 : BitVec 8)
    (pad38 : List (BitVec 8)) (hp : pad38.length = 38) :
    (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full [b0] ∗
      ptsTo (p + 9#64) .full [b1] ∗ ptsTo (p + 10#64) .full pad38) =
      ptsTo p .full (leBytes64 w ++ ([b0] ++ ([b1] ++ pad38))) := by
  have h1 := ptsTo_append (addr := p + 9#64) (dq := .full) (bs1 := [b1]) (bs2 := pad38) (by simp [hp])
  have h2 := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := [b0]) (bs2 := [b1] ++ pad38) (by simp [hp])
  have h3 := pack_ptsTo_u64_tail p w ([b0] ++ ([b1] ++ pad38)) (by simp [hp])
  simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
  rw [← h3, ← h1, ← h2]

private theorem pack_rustVecU8 (block : BitVec 64 → Nat → SepProp)
    (vp ptr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hvp_bd : vp.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap)
    (hc63 : cap < 2 ^ 63) (hpne : ptr ≠ 0#64) (hbd : ptr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vp .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vp + 8#64) .full ptr ∗
     ptsToU64 (vp + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
     (if cap = 0 then emp else ptsTo ptr .full bs ∗
       ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap)) ⊢
    RustVecU8Own block vp .full bs := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ ptr)
  simp only [↓reduceIte]
  exact pure_sepConj_intro_left ⟨hvp_bd, hle, hc63, hpne, hbd⟩ Entails.rfl

private theorem rustVecU8Own_nil (block : BitVec 64 → Nat → SepProp) (vp : BitVec 64)
    (hbd : vp.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 vp .full 0#64 ∗ ptsToU64 (vp + 8#64) .full 1#64 ∗ ptsToU64 (vp + 16#64) .full 0#64) ⊢
      RustVecU8Own block vp .full [] := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  simp only [List.length_nil, ↓reduceIte, AtomSep.sepConj_emp]
  exact pure_sepConj_intro_left ⟨hbd, Nat.le_refl 0, by decide, by decide, by decide⟩ Entails.rfl

private theorem prostDecodeErrorBox4_of_inner {block : BitVec 64 → Nat → SepProp}
    {boxPtr : BitVec 64} {kindBytes : List (BitVec 8)} {cap : Nat} {es : List ProstStackEntry}
    (hk : ProstKindNonOwning kindBytes) (hc : cap ≤ 4) :
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es ⊢ ProstDecodeErrorBoxOwn block 4 boxPtr := by
  unfold ProstDecodeErrorBoxOwn
  refine Entails.trans ?_ (sepExists_intro _ kindBytes)
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ es)
  exact pure_sepConj_intro_left ⟨hk, hc⟩ Entails.rfl

private theorem prostDecodeErrorBox4_of_err0 (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) :
    CliProstDecodeErr0Own block boxPtr ⊢ ProstDecodeErrorBoxOwn block 4 boxPtr :=
  sepExists_elim fun _ => pure_sepConj_elim_left fun hk => prostDecodeErrorBox4_of_inner hk (by decide)

private theorem prostDecodeErrorInner_peek_nz (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry) :
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es ⊢
      ⌜boxPtr ≠ 0#64⌝ ∗ ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es := by
  unfold ProstDecodeErrorInnerOwn
  refine sepExists_elim fun sp => pure_sepConj_elim_left fun hbnd => ?_
  let body : BitVec 64 → SepProp := fun stackPtr =>
    ⌜boxPtr ≠ 0#64 ∧ boxPtr.toNat % 16 = 0 ∧ boxPtr.toNat + 72 ≤ USER_VA_LIMIT ∧
      boxPtr.toNat + 72 ≤ 2 ^ 64 ∧ kindBytes.length = 48⌝ ∗
    ptsToU64 boxPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (boxPtr + 8#64) .full stackPtr ∗
    ptsToU64 (boxPtr + 16#64) .full (BitVec.ofNat 64 es.length) ∗
    ptsTo (boxPtr + 24#64) .full kindBytes ∗
    block boxPtr 72 ∗ ProstStackBufOwn block cap stackPtr es
  exact pure_sepConj_intro_left hbnd.1
    (Entails.trans (pure_sepConj_intro_left hbnd Entails.rfl) (sepExists_intro body sp))

private theorem prostStackBytes_len : ∀ es : List ProstStackEntry, (prostStackBytes es).length = 32 * es.length
  | [] => rfl
  | _ :: es => by
    simp only [prostStackBytes, prostStackEntryBytes, List.length_append, List.length_cons,
      AtomSep.length_leBytes64, prostStackBytes_len es]; omega

private theorem speTag_decode_facts {k : Nat} (hk : k < 11) :
    (speTagBaseWord + BitVec.ofNat 64 k).msb = true ∧
    (speTagBaseWord + BitVec.ofNat 64 k) ^^^ 0x8000000000000000#64 = BitVec.ofNat 64 k ∧
    decide (11#64 ≤ BitVec.ofNat 64 k) = false := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => decide
  | _ + 11 => omega

private theorem lsl5_mul32 {cap : Nat} (h : 32 * cap ≤ MAX_MALLOC_REQ) :
    BitVec.ofNat 64 cap <<< 5 = BitVec.ofNat 64 (32 * cap) := by
  have h63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

private theorem cli_drop_glue_decode_error_in_parse_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (boxPtr : BitVec 64) (maxStackCap physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueDecodeErrorAtom.id) ctx
      (dropGlueDecodeErrorBoxSpec m.Heap m.Block boxPtr maxStackCap physAvail slotsAvail
        m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGlueDecodeErrorAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hdpl : CliStoresDropPlacement pl := ⟨hpl.runtime, hpl.no_veneers⟩
  have hven_stack := hpl.no_veneers cliDropGlueDecodeErrorAtom.id 0x44
  have hven_box := hpl.no_veneers cliDropGlueDecodeErrorAtom.id 0x5c
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [dropGlueDecodeErrorBoxSpec]
  sym_open_inv [ProstDecodeErrorBoxOwn, ProstDecodeErrorInnerOwn]
  rcases ‹ProstKindNonOwning kindBytes› with ⟨hkind48, k, hk11, htake8⟩
  subst ‹rb0.x0 = boxPtr›
  have hsplit_kind : ptsTo (rb0.x0 + 24#64) .full kindBytes =
      (ptsToU64 (rb0.x0 + 24#64) .full (speTagBaseWord + BitVec.ofNat 64 k) ∗
       ptsTo (rb0.x0 + 32#64) .full (kindBytes.drop 8)) := by
    conv_lhs => rw [← List.take_append_drop 8 kindBytes, htake8]
    have h := pack_ptsTo_u64_tail (rb0.x0 + 24#64) (speTagBaseWord + BitVec.ofNat 64 k)
      (kindBytes.drop 8) (by simp [hkind48])
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h.symm
  sep_rw [Entails.of_eq hsplit_kind]
  obtain ⟨hmsb, hxor, hcs_false⟩ := speTag_decode_facts hk11
  sym_stack_alloc 32; sym_steps to 0x2c; sym_branch hbhs
  · exfalso; rw [hxor, hcs_false] at hbhs; cases hbhs
  · dsimp only [ProstStackBufOwn]
    have htail : ∀ (rAt : MachineRegs) (hsp_r : rAt.sp = rb0.sp - 32#64)
        (hx19_r : rAt.x19 = rb0.x0)
        (hcs_r : CalleeSavedPreserved rb0 { rAt with x19 := rb0.x19, x20 := rb0.x20, x29 := rb0.x29, sp := rb0.sp }),
        Reaches onExit (pl.atomAddr cliDropGlueDecodeErrorAtom.id + 0x48#64)
          (ctx ∗ regsOwn rAt ∗ StackBelow (rb0.sp - 32#64) m.freeStackNeed ∗
            ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
            ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (rb0.x0 + 8#64) .full stackPtr ∗
            ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 es.length) ∗
            ptsToU64 (rb0.x0 + 24#64) .full (speTagBaseWord + BitVec.ofNat 64 k) ∗
            ptsTo (rb0.x0 + 32#64) .full (kindBytes.drop 8) ∗
            m.Block rb0.x0 72 ∗ m.Heap physAvail slotsAvail)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (32 + m.freeStackNeed) ∗ m.Heap physAvail slotsAvail) := by
      intro rAt hsp_r hx19_r hcs_r
      have hr_eq : rAt = { rAt with x19 := rb0.x0, sp := rb0.sp - 32#64 } := by
        cases rAt; dsimp at hsp_r hx19_r; subst hsp_r hx19_r; rfl
      rw [hr_eq]; sym_steps to 0x5c; sym_stack_free
      refine reaches_forget_vecHdr24 rb0.x0 _ _ _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_niche_tail (rb0.x0 + 24#64) _ 48
        (by rw [show (rb0.x0 + 24#64) + 8#64 = rb0.x0 + 32#64 by bv_omega]; sep_frame; exact Entails.rfl)
        (by simp [hkind48]) ?_
      refine reaches_merge_uninit rb0.x0 24 48 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_step; sym_bind_regs rbTail
      refine Reaches.mono_post (fun _ => by simp only [AtomSep.emp_sepConj]; exact Entails.rfl)
        (reaches_finish_tail_dealloc (R := emp) m rb0 rbTail rb0.x0 72 physAvail slotsAvail
          (32 + m.freeStackNeed) hdpl hrt hm hsp0 (by omega) rfl ?_ ⟨‹rb0.x0 ≠ 0#64›, rfl⟩ (by sep_frame))
      exact { x19_eq := rfl, x20_eq := rfl, x21_eq := hcs_r.x21_eq, x22_eq := hcs_r.x22_eq,
              x23_eq := hcs_r.x23_eq, x24_eq := hcs_r.x24_eq, x25_eq := hcs_r.x25_eq,
              x26_eq := hcs_r.x26_eq, x27_eq := hcs_r.x27_eq, x28_eq := hcs_r.x28_eq,
              x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcs_r.d8_eq, d9_eq := hcs_r.d9_eq, d10_eq := hcs_r.d10_eq, d11_eq := hcs_r.d11_eq,
              d12_eq := hcs_r.d12_eq, d13_eq := hcs_r.d13_eq, d14_eq := hcs_r.d14_eq, d15_eq := hcs_r.d15_eq }
    by_cases hcap_pos : 0 < cap
    · simp only [hcap_pos, ↓reduceIte]
      sym_open_inv as ⟨hesCap, h32Max, hstNe, _, _, hstBnd⟩
      have h63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide
      have hc_ne0 : (BitVec.ofNat 64 cap == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_zero_iff (by omega)).mp hz; omega
      sym_steps to 0x34; sym_branch hcbz
      refine reaches_forget_ptsTo stackPtr (32 * es.length) (by sep_frame; exact Entails.rfl)
        (prostStackBytes_len es) ?_
      refine reaches_merge_uninit stackPtr (32 * es.length) (32 * cap - 32 * es.length) (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      rw [show 32 * es.length + (32 * cap - 32 * es.length) = 32 * cap by omega]
      sym_steps; rw [lsl5_mul32 h32Max]
      sym_call (dealloc_no_refund_in_runtime_ctx m stackPtr (32 * cap) physAvail slotsAvail hdpl hrt hm)
      have hcs_c : CalleeSavedPreserved _ _ := ‹_›
      sym_bind_regs rAt
      refine Reaches.mono_pre (by rw [Nat.add_sub_cancel_left]; sep_perm) (htail rAt rfl rfl
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
          x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcs_c.d8_eq, d9_eq := hcs_c.d9_eq, d10_eq := hcs_c.d10_eq, d11_eq := hcs_c.d11_eq,
          d12_eq := hcs_c.d12_eq, d13_eq := hcs_c.d13_eq, d14_eq := hcs_c.d14_eq, d15_eq := hcs_c.d15_eq })
    · have hc0 : cap = 0 := by omega
      subst hc0; simp only [Nat.lt_irrefl, ↓reduceIte]; sym_open_inv as ⟨_, _⟩
      sym_steps to 0x48
      sym_bind_regs rAt
      exact Reaches.mono_pre (by rw [Nat.add_sub_cancel_left]; sep_perm) (htail rAt rfl rfl {})

/-! ## 2. Stack-Frame Invariants & Shared Epilogues (`+0x290`, `+0x288`, `+0x174`) -/

private def SpkSavedRegs (rb r : MachineRegs) : Prop :=
  r.sp = rb.sp - 224#64 ∧ r.x29 = (rb.sp - 224#64) + 160#64 ∧
  r.x19 = rb.x0 ∧ r.x24 = (rb.sp - 224#64) + 16#64 ∧
  CalleeSavedPreserved rb
    { r with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
             x23 := rb.x23, x24 := rb.x24, x29 := rb.x29, sp := rb.sp }

private theorem spkSavedRegs_step {rb r1 r2 : MachineRegs} (hs : SpkSavedRegs rb r1)
    (hsp : r2.sp = rb.sp - 224#64 := by rfl)
    (hx29 : r2.x29 = (rb.sp - 224#64) + 160#64 := by rfl)
    (hx19 : r2.x19 = rb.x0 := by rfl)
    (hx24 : r2.x24 = (rb.sp - 224#64) + 16#64 := by rfl)
    (hnext : CalleeSavedPreserved
      { r1 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                x23 := rb.x23, x24 := rb.x24, x29 := rb.x29, sp := rb.sp }
      { r2 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                x23 := rb.x23, x24 := rb.x24, x29 := rb.x29, sp := rb.sp } := by exact {}) :
    SpkSavedRegs rb r2 :=
  ⟨hsp, hx29, hx19, hx24, CalleeSavedPreserved.trans hs.2.2.2.2 hnext⟩

private theorem spkSavedRegs_after_call {rb rCur rMid rbRet : MachineRegs}
    (hs : SpkSavedRegs rb rCur) (hcall : CalleeSavedPreserved rMid rbRet)
    (hsp : rMid.sp = rb.sp - 224#64 := by rfl)
    (hx29 : rMid.x29 = (rb.sp - 224#64) + 160#64 := by rfl)
    (hx19 : rMid.x19 = rb.x0 := by rfl)
    (hx24 : rMid.x24 = (rb.sp - 224#64) + 16#64 := by rfl)
    (hmid : CalleeSavedPreserved
      { rCur with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
                  x23 := rMid.x23, x24 := rMid.x24, x29 := rMid.x29, sp := rMid.sp } rMid := by exact {}) :
    SpkSavedRegs rb
      { rbRet with
        x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
        x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25, x26 := rMid.x26,
        x27 := rMid.x27, x28 := rMid.x28, x29 := rMid.x29, sp := rMid.sp } := by
  rcases hs with ⟨_, _, _, _, hcs⟩
  exact ⟨hsp, hx29, hx19, hx24, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
    x25_eq := hmid.x25_eq.trans hcs.x25_eq, x26_eq := hmid.x26_eq.trans hcs.x26_eq,
    x27_eq := hmid.x27_eq.trans hcs.x27_eq, x28_eq := hmid.x28_eq.trans hcs.x28_eq,
    x29_eq := rfl, sp_eq := rfl,
    d8_eq := hcall.d8_eq.trans (hmid.d8_eq.trans hcs.d8_eq),
    d9_eq := hcall.d9_eq.trans (hmid.d9_eq.trans hcs.d9_eq),
    d10_eq := hcall.d10_eq.trans (hmid.d10_eq.trans hcs.d10_eq),
    d11_eq := hcall.d11_eq.trans (hmid.d11_eq.trans hcs.d11_eq),
    d12_eq := hcall.d12_eq.trans (hmid.d12_eq.trans hcs.d12_eq),
    d13_eq := hcall.d13_eq.trans (hmid.d13_eq.trans hcs.d13_eq),
    d14_eq := hcall.d14_eq.trans (hmid.d14_eq.trans hcs.d14_eq),
    d15_eq := hcall.d15_eq.trans (hmid.d15_eq.trans hcs.d15_eq) }⟩

private theorem spk_csp_of_epilogue {rb rMid rEnd : MachineRegs} (hs : SpkSavedRegs rb rMid)
    (hx19 : rEnd.x19 = rb.x19 := by rfl) (hx20 : rEnd.x20 = rb.x20 := by rfl)
    (hx21 : rEnd.x21 = rb.x21 := by rfl) (hx22 : rEnd.x22 = rb.x22 := by rfl)
    (hx23 : rEnd.x23 = rb.x23 := by rfl) (hx24 : rEnd.x24 = rb.x24 := by rfl)
    (hx25 : rEnd.x25 = rMid.x25 := by rfl) (hx26 : rEnd.x26 = rMid.x26 := by rfl)
    (hx27 : rEnd.x27 = rMid.x27 := by rfl) (hx28 : rEnd.x28 = rMid.x28 := by rfl)
    (hx29 : rEnd.x29 = rb.x29 := by rfl) (hsp : rEnd.sp = rb.sp := by rfl)
    (hsimd : rEnd.simd.v8.truncate 64 = rMid.simd.v8.truncate 64 ∧
      rEnd.simd.v9.truncate 64 = rMid.simd.v9.truncate 64 ∧
      rEnd.simd.v10.truncate 64 = rMid.simd.v10.truncate 64 ∧
      rEnd.simd.v11.truncate 64 = rMid.simd.v11.truncate 64 ∧
      rEnd.simd.v12.truncate 64 = rMid.simd.v12.truncate 64 ∧
      rEnd.simd.v13.truncate 64 = rMid.simd.v13.truncate 64 ∧
      rEnd.simd.v14.truncate 64 = rMid.simd.v14.truncate 64 ∧
      rEnd.simd.v15.truncate 64 = rMid.simd.v15.truncate 64 := by
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    CalleeSavedPreserved rb rEnd := by
  rcases hs with ⟨_, _, _, _, hcs⟩; rcases hsimd with ⟨s8, s9, s10, s11, s12, s13, s14, s15⟩
  exact {
    x19_eq := hx19, x20_eq := hx20, x21_eq := hx21, x22_eq := hx22,
    x23_eq := hx23, x24_eq := hx24,
    x25_eq := hx25.trans hcs.x25_eq, x26_eq := hx26.trans hcs.x26_eq,
    x27_eq := hx27.trans hcs.x27_eq, x28_eq := hx28.trans hcs.x28_eq,
    x29_eq := hx29, sp_eq := hsp,
    d8_eq := s8.trans hcs.d8_eq, d9_eq := s9.trans hcs.d9_eq,
    d10_eq := s10.trans hcs.d10_eq, d11_eq := s11.trans hcs.d11_eq,
    d12_eq := s12.trans hcs.d12_eq, d13_eq := s13.trans hcs.d13_eq,
    d14_eq := s14.trans hcs.d14_eq, d15_eq := s15.trans hcs.d15_eq }

private def SpkSavedArea (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 224#64) subStack ∗
  ptsTo (rb.sp - 224#64 + 160#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 224#64 + 176#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (rb.sp - 224#64 + 192#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 224#64 + 208#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

private def SpkFieldsStackOwn (block : BitVec 64 → Nat → SepProp)
    (sp0 : BitVec 64) (rec : SignedPreKeyRecordStructure) : SepProp :=
  RustVecU8Own block (sp0 + 16#64) .full rec.publicKey ∗
  RustVecU8Own block (sp0 + 40#64) .full rec.privateKey ∗
  RustVecU8Own block (sp0 + 64#64) .full rec.signature ∗
  ptsToU64 (sp0 + 88#64) .full rec.timestamp ∗
  ptsToU32 (sp0 + 96#64) .full rec.id ∗
  ptsToUninit (sp0 + 100#64) 4

private def SpkDecodePost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (opt : Option SignedPreKeyRecordStructure)
    (physOut slotsOut : Nat) (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
      StackBelow rb.sp (224 + spkDecodeSubStack m) ∗
      (SignedPreKeyDecodeResultOwn m.Block sretPtr opt ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physOut slotsOut)

private def SpkLoopIH {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl)
    (slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (opt : Option SignedPreKeyRecordStructure)
    (curLen physOut slotsOut : Nat) (rb : MachineRegs) : Prop :=
  ∀ (nextBs : List (BitVec 8)) (rec' : SignedPreKeyRecordStructure) (paNext saNext : Nat),
    nextBs.length < curLen → 1 ≤ nextBs.length → nextBs.length ≤ bs.length →
    nextBs = bs.drop (bs.length - nextBs.length) →
    opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs →
    spkLoopPhys (spkDecodeSteps nextBs.length rec' nextBs) ≤ paNext →
    spkLoopSlots (spkDecodeSteps nextBs.length rec' nextBs) ≤ saNext →
    physOut ≤ paNext - spkLoopPhys (spkDecodeSteps nextBs.length rec' nextBs) →
    slotsOut ≤ saNext - spkLoopSlots (spkDecodeSteps nextBs.length rec' nextBs) →
    ∀ (rLoop : MachineRegs), SpkSavedRegs rb rLoop →
      Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x68#64)
        (ctx ∗ regsOwn rLoop ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
          SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec' ∗
          CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
            (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs ∗
          ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗ ptsToUninit rb.x0 88 ∗
          ptsTo slicePtr dqSlice bs ∗ m.Heap paNext saNext)
        (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb)

private theorem spk_sub224_bound {rb : MachineRegs} {n : Nat} (hsp224 : 224 + n ≤ rb.sp.toNat) :
    (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := by
  have hle : (224#64 : BitVec 64) ≤ rb.sp := by rw [BitVec.le_def]; change 224 ≤ rb.sp.toNat; omega
  have hlt := rb.sp.isLt
  rw [BitVec.toNat_sub_of_le hle]; change rb.sp.toNat - 224 + 224 ≤ 2 ^ 64; omega

private theorem spk_reaches_clear_vec_buf {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (block : BitVec 64 → Nat → SepProp) (bufPtr : BitVec 64) (cap : Nat)
    (v : List (BitVec 8)) {post : BitVec 64 → SepProp}
    (hle : v.length ≤ cap) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hextract : P ⊢
      (if cap = 0 then emp
       else ptsTo bufPtr .full v ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block bufPtr cap) ∗ F)
    (hk : Reaches onExit pc ((if cap = 0 then emp else ptsToUninit bufPtr cap ∗ block bufPtr cap) ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hextract ?_
  by_cases hc0 : cap = 0
  · simp only [hc0, ↓reduceIte] at hk ⊢; exact hk
  · simp only [hc0, ↓reduceIte] at hk ⊢
    have hm : (ptsToUninit bufPtr v.length ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length)) ⊢
        ptsToUninit bufPtr cap := by
      have hu := ptsToUninit_add (addr := bufPtr) (m := v.length) (n := cap - v.length) (by omega)
      rw [show v.length + (cap - v.length) = cap by omega] at hu; exact Entails.of_eq hu.symm
    have hclr := Entails.trans
      (sepConj_mono_left (ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block bufPtr cap)
        (ptsTo_uninit_of_full bufPtr v))
      (Entails.trans (bupd_frame_r _ _)
        (AtomSep.bupd_mono (Entails.trans (by sep_perm) (sepConj_mono_left (block bufPtr cap) hm))))
    exact Reaches.bupd_left (Entails.trans (sepConj_mono_left F hclr) (bupd_frame_r _ F)) hk

private theorem spk_reaches_open_vec {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (block : BitVec 64 → Nat → SepProp) (vp : BitVec 64) (bs : List (BitVec 8))
    {post : BitVec 64 → SepProp}
    (hextract : P ⊢ RustVecU8Own block vp .full bs ∗ F)
    (hk : ∀ (cap : Nat) (ptr : BitVec 64),
      vp.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 → ptr ≠ 0#64 →
      ptr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc
        ((ptsToU64 vp .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vp + 8#64) .full ptr ∗
          ptsToU64 (vp + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          (if cap = 0 then emp else ptsTo ptr .full bs ∗
            ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap)) ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hextract ?_
  sym_open_inv [RustVecU8Own] as ⟨cap, ptr, h1, h2, h3, h4, h5⟩
  exact Reaches.mono_pre (by simp only [↓reduceIte]; sep_perm) (hk cap ptr h1 h2 h3 h4 h5)

private theorem forget_cursor_and_slice {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (sp0 dPtr dLen : BitVec 64) {post : BitVec 64 → SepProp}
    (hextract : rest ⊢ (ptsToU64 (sp0 + 104#64) .full sp0 ∗
       ptsToU64 sp0 .full dPtr ∗ ptsToU64 (sp0 + 8#64) .full dLen) ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ ((ptsToUninit sp0 16 ∗ ptsToUninit (sp0 + 104#64) 8) ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  sep_rw [Entails.of_eq (ptsToU64_pair_eq sp0 dPtr dLen).symm]
  forget_pts sp0 (leBytes64 dPtr ++ leBytes64 dLen) 16 (by simp [leBytes64])
  forget_pts (sp0 + 104#64) (leBytes64 sp0) 8 (by simp [leBytes64])
  exact Reaches.mono_pre (by sep_perm) hk

private theorem spk_bm_budget {stepPhys curSteps paCur saCur physOut slotsOut : Nat}
    (hstep : stepPhys ≤ 2 * IO_STEP_PHYS) (hpos : 1 ≤ curSteps)
    (hpa_cur : spkLoopPhys curSteps ≤ paCur) (hsa_cur : spkLoopSlots curSteps ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys curSteps)
    (hsa_rem : slotsOut ≤ saCur - spkLoopSlots curSteps) :
    2 * stepPhys ≤ paCur ∧ 72 ≤ saCur ∧
    IO_STEP_PHYS ≤ paCur - 2 * stepPhys ∧ IO_STEP_SLOTS ≤ saCur - 72 ∧
    physOut ≤ paCur - 2 * stepPhys - IO_STEP_PHYS ∧
    slotsOut ≤ saCur - 72 - IO_STEP_SLOTS ∧
    (∀ nextSteps, nextSteps + 1 ≤ curSteps →
      spkLoopPhys nextSteps ≤ paCur - 2 * stepPhys ∧ spkLoopSlots nextSteps ≤ saCur - 72 ∧
      physOut ≤ (paCur - 2 * stepPhys) - spkLoopPhys nextSteps ∧
      slotsOut ≤ (saCur - 72) - spkLoopSlots nextSteps) := by
  have h5p : 5 * IO_STEP_PHYS ≤ spkLoopPhys curSteps := Nat.mul_le_mul_right IO_STEP_PHYS (by omega)
  have h5s : 5 * IO_STEP_SLOTS ≤ spkLoopSlots curSteps := Nat.mul_le_mul_right IO_STEP_SLOTS (by omega)
  have hs36 : IO_STEP_SLOTS = 36 := rfl
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun nextSteps hlt1 => ?_⟩
  have hdp : spkLoopPhys nextSteps + 4 * IO_STEP_PHYS ≤ spkLoopPhys curSteps := by
    unfold spkLoopPhys; rw [← Nat.add_mul]; exact Nat.mul_le_mul_right IO_STEP_PHYS (by omega)
  have hds : spkLoopSlots nextSteps + 4 * IO_STEP_SLOTS ≤ spkLoopSlots curSteps := by
    unfold spkLoopSlots; rw [← Nat.add_mul]; exact Nat.mul_le_mul_right IO_STEP_SLOTS (by omega)
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem spk_step1_budget {curSteps paCur saCur physOut slotsOut : Nat}
    (hpa_cur : spkLoopPhys curSteps ≤ paCur) (hsa_cur : spkLoopSlots curSteps ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys curSteps)
    (hsa_rem : slotsOut ≤ saCur - spkLoopSlots curSteps) :
    2 * IO_STEP_PHYS ≤ paCur ∧ 2 * IO_STEP_SLOTS ≤ saCur ∧
    physOut ≤ paCur - 2 * IO_STEP_PHYS ∧ slotsOut ≤ saCur - 2 * IO_STEP_SLOTS ∧
    mallocPhysCost 72 ≤ paCur ∧ mallocSlotsCost 72 ≤ saCur ∧
    IO_STEP_PHYS ≤ paCur - mallocPhysCost 72 ∧ IO_STEP_SLOTS ≤ saCur - mallocSlotsCost 72 ∧
    physOut ≤ paCur - mallocPhysCost 72 - IO_STEP_PHYS ∧
    slotsOut ≤ saCur - mallocSlotsCost 72 - IO_STEP_SLOTS ∧
    physOut ≤ paCur - mallocPhysCost 72 ∧ slotsOut ≤ saCur - mallocSlotsCost 72 ∧
    (∀ nextSteps, nextSteps ≤ curSteps →
      spkLoopPhys nextSteps ≤ paCur ∧ spkLoopSlots nextSteps ≤ saCur ∧
      physOut ≤ paCur - spkLoopPhys nextSteps ∧ slotsOut ≤ saCur - spkLoopSlots nextSteps) := by
  have h2p : 2 * IO_STEP_PHYS ≤ spkLoopPhys curSteps := Nat.mul_le_mul_right IO_STEP_PHYS (by omega)
  have h2s : 2 * IO_STEP_SLOTS ≤ spkLoopSlots curSteps := Nat.mul_le_mul_right IO_STEP_SLOTS (by omega)
  have hm72 : mallocPhysCost 72 ≤ IO_STEP_PHYS ∧ mallocSlotsCost 72 ≤ IO_STEP_SLOTS := by decide
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, fun nextSteps hle => ?_⟩
  have hdp : spkLoopPhys nextSteps ≤ spkLoopPhys curSteps := Nat.mul_le_mul_right IO_STEP_PHYS (by omega)
  have hds : spkLoopSlots nextSteps ≤ spkLoopSlots curSteps := Nat.mul_le_mul_right IO_STEP_SLOTS (by omega)
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem spk_off_eq (sp0 : BitVec 64) :
    (sp0 + 160#64) - 56#64 = sp0 + 104#64 ∧ (sp0 + 160#64) - 48#64 = sp0 + 112#64 ∧
    (sp0 + 160#64) - 40#64 = sp0 + 120#64 ∧ (sp0 + 160#64) - 39#64 = sp0 + 121#64 ∧
    (sp0 + 16#64) + 24#64 = sp0 + 40#64 ∧ (sp0 + 16#64) + 48#64 = sp0 + 64#64 ∧
    (sp0 + 16#64) + 64#64 = sp0 + 80#64 ∧ (sp0 + 16#64) + 80#64 = sp0 + 96#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

private theorem ubfm3_lsr3_eq {key : BitVec 64} (hlt : key.toNat < 2 ^ 32) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (key.truncate 32) >>> 3))
    else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
      BitVec.zeroExtend 64 ((key.truncate 32).sshiftRight 3)
    else BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (key.truncate 32) >>> 3 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 29 - 1)))) =
      BitVec.ofNat 64 (key.toNat / 8) := by
  change BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (key.truncate 32) >>> 3)) =
    BitVec.ofNat 64 (key.toNat / 8)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem spk_tag_gt5_conds {tag : Nat} (hge6 : 6 ≤ tag) (hlt29 : tag < 2 ^ 29) :
    let w := BitVec.ofNat 32 tag
    w.sle 2#32 = false ∧ (w == 3#32) = false ∧ (w == 4#32) = false ∧ (w != 5#32) = true := by
  intro w
  have hw_toNat : w.toNat = tag := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hw_toInt : w.toInt = (tag : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, hw_toNat]; simp only [show 2 * tag < 2 ^ 32 by omega, ↓reduceIte]
  have h1 : w.sle 2#32 = false := by
    rw [BitVec.sle_eq_decide, Bool.eq_false_iff]; intro h
    have hi := of_decide_eq_true h
    rw [hw_toInt, show (2#32 : BitVec 32).toInt = 2 by decide] at hi; omega
  have hne : ∀ k < 6, (w == BitVec.ofNat 32 k) = false := fun k hk => by
    rw [Bool.eq_false_iff]; intro h
    have he := congrArg BitVec.toNat (beq_iff_eq.mp h)
    rw [hw_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at he; omega
  refine ⟨h1, hne 3 (by omega), hne 4 (by omega), ?_⟩
  rw [bne_iff_ne]; intro he; have h5 := hne 5 (by omega); rw [he] at h5; simp at h5

private inductive SpkBytesField | pubKey | privKey | sig

private def spkBytesTagNum : SpkBytesField → Nat | .pubKey => 2 | .privKey => 3 | .sig => 4
private def spkBytesEntryOff : SpkBytesField → BitVec 64 | .pubKey => 0xec#64 | .privKey => 0x4c#64 | .sig => 0x100#64
private def spkBytesFieldOff : SpkBytesField → BitVec 64 | .pubKey => 16#64 | .privKey => 40#64 | .sig => 64#64
private def spkBytesFieldGet (rec : SignedPreKeyRecordStructure) : SpkBytesField → List (BitVec 8)
  | .pubKey => rec.publicKey | .privKey => rec.privateKey | .sig => rec.signature
private def spkBytesFieldSet (rec : SignedPreKeyRecordStructure) (v : List (BitVec 8)) :
    SpkBytesField → SignedPreKeyRecordStructure
  | .pubKey => { rec with publicKey := v } | .privKey => { rec with privateKey := v } | .sig => { rec with signature := v }

/-! ## 3. Epilogues, Tag Branches, & Strong-Induction Field Loop -/

section SpkDecodeImpl

attribute [local irreducible] SignedPreKeyDecodeResultOwn ProstDecodeErrorBoxOwn

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {r : MachineRegs} (m : MallocngIface onExit pl) (slicePtr : BitVec 64) (dqSlice : Dfrac)
  (bs : List (BitVec 8)) (physOut slotsOut : Nat) (rb : MachineRegs)

private theorem spk_err_ret_at_2e0 (errPtr : BitVec 64) (paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64)
    (hpa_rem : physOut ≤ paCur) (hsa_rem : slotsOut ≤ saCur)
    (hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl) (hs : SpkSavedRegs rb r) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x2e0#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 160 ∗
        ptsTo rb.x0 .full (leBytes64 vecNoneNicheWord ++ leBytes64 errPtr) ∗
        ptsToUninit (rb.x0 + 16#64) 72 ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs none physOut slotsOut rb) := by
  dsimp only [SpkSavedArea, SpkDecodePost]
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r; subst hsp_r; rfl]
  refine spk_reaches_materialize_any (rb.x0 + 16#64) 72 (by sep_frame; exact Entails.rfl)
    fun tail72 htail72 => ?_
  sym_steps; sym_stack_free; sym_bind_regs rEnd
  refine AtomSep.Reaches.ret (Q := fun _ =>
    StackBelow rb.sp (224 + spkDecodeSubStack m) ∗
    (SignedPreKeyDecodeResultOwn m.Block rb.x0 none ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physOut slotsOut))
    rfl (spk_csp_of_epilogue (rEnd := rEnd) hs) ?_
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  have hpack : (ptsTo rb.x0 .full (leBytes64 vecNoneNicheWord ++ leBytes64 errPtr) ∗
      ptsTo (rb.x0 + 16#64) .full tail72 ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr) ⊢
      SignedPreKeyDecodeResultOwn m.Block rb.x0 none := by
    rw [ptsToU64_pair_eq rb.x0 vecNoneNicheWord errPtr]; unfold SignedPreKeyDecodeResultOwn
    refine Entails.trans ?_ (sepExists_intro _ errPtr)
    refine Entails.trans ?_ (sepExists_intro _ tail72)
    exact pure_sepConj_intro_left ⟨hsret_bd, htail72⟩ (by sep_perm)
  sep_rw [hpack, m.Heap_mono hpa_rem hsa_rem]; sep_frame

private theorem spk_err_free3_at_2cc (errPtr ptr3 : BitVec 64) (cap3 paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64) (hc3_63 : cap3 < 2 ^ 63) (hp3_ne : ptr3 ≠ 0#64)
    (hpa_rem : physOut ≤ paCur) (hsa_rem : slotsOut ≤ saCur)
    (hpl : CliParsePlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl)
    (hext : CliParseExtDeps onExit pl ctx m) (hs : SpkSavedRegs rb r)
    (hx20 : r.x20 = BitVec.ofNat 64 cap3) (hx21 : r.x21 = ptr3) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x2cc#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 160 ∗
        (if cap3 = 0 then emp else ptsToUninit ptr3 cap3 ∗ m.Block ptr3 cap3) ∗
        ptsTo rb.x0 .full (leBytes64 vecNoneNicheWord ++ leBytes64 errPtr) ∗
        ptsToUninit (rb.x0 + 16#64) 72 ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs none physOut slotsOut rb) := by
  have hfree_stack : m.freeStackNeed ≤ spkDecodeSubStack m := (spkDecodeSubStack_bounds m).2.2.2.2.2.1
  have hv2dc := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x2dc
  have hdpl : CliStoresDropPlacement pl := ⟨hpl.runtime, hpl.no_veneers⟩
  dsimp only [SpkSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x0, x20 := BitVec.ofNat 64 cap3, x21 := ptr3,
      x24 := (rb.sp - 224#64) + 16#64, x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r hx20 hx21
    subst hsp_r hx29_r hx19_r hx24_r hx20 hx21; rfl]
  by_cases hc3 : cap3 = 0
  · subst hc3; simp only [↓reduceIte]; sym_steps to 0x2e0
    apply reaches_perm_from_2nd
    · exact spk_err_ret_at_2e0 m slicePtr dqSlice bs physOut slotsOut rb errPtr paCur saCur
        hsp hsp224 hsret_bd hpa_rem hsa_rem hcode (spkSavedRegs_step hs)
    · unfold SpkSavedArea; sep_frame
  · simp only [hc3, ↓reduceIte]
    have h63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
    have hc_ne0 : (BitVec.ofNat 64 cap3 == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz; exact hc3 ((ofNat64_eq_zero_iff (by omega)).mp hz)
    sym_steps to 0x2dc
    sym_call (dealloc_no_refund_in_runtime_ctx m ptr3 cap3 paCur saCur hdpl hext.runtimeCtx hext.mallocCtx)
    have hs_call := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›
    apply reaches_perm_from_2nd
    · exact spk_err_ret_at_2e0 m slicePtr dqSlice bs physOut slotsOut rb errPtr paCur saCur
        hsp hsp224 hsret_bd hpa_rem hsa_rem hcode hs_call
    · unfold SpkSavedArea; sep_frame

private theorem spk_err_free2_at_2b8 (errPtr ptr2 ptr3 : BitVec 64) (cap2 cap3 paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64)
    (hc2_63 : cap2 < 2 ^ 63) (hp2_ne : ptr2 ≠ 0#64) (hc3_63 : cap3 < 2 ^ 63) (hp3_ne : ptr3 ≠ 0#64)
    (hpa_rem : physOut ≤ paCur) (hsa_rem : slotsOut ≤ saCur)
    (hpl : CliParsePlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl)
    (hext : CliParseExtDeps onExit pl ctx m) (hs : SpkSavedRegs rb r)
    (hx22 : r.x22 = BitVec.ofNat 64 cap2) (hx23 : r.x23 = ptr2)
    (hx20 : r.x20 = BitVec.ofNat 64 cap3) (hx21 : r.x21 = ptr3) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x2b8#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 160 ∗
        (if cap2 = 0 then emp else ptsToUninit ptr2 cap2 ∗ m.Block ptr2 cap2) ∗
        (if cap3 = 0 then emp else ptsToUninit ptr3 cap3 ∗ m.Block ptr3 cap3) ∗
        ptsTo rb.x0 .full (leBytes64 vecNoneNicheWord ++ leBytes64 errPtr) ∗
        ptsToUninit (rb.x0 + 16#64) 72 ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs none physOut slotsOut rb) := by
  have hfree_stack : m.freeStackNeed ≤ spkDecodeSubStack m := (spkDecodeSubStack_bounds m).2.2.2.2.2.1
  have hv2c8 := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x2c8
  have hdpl : CliStoresDropPlacement pl := ⟨hpl.runtime, hpl.no_veneers⟩
  dsimp only [SpkSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x0, x20 := BitVec.ofNat 64 cap3, x21 := ptr3, x22 := BitVec.ofNat 64 cap2, x23 := ptr2,
      x24 := (rb.sp - 224#64) + 16#64, x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r hx22 hx23 hx20 hx21
    subst hsp_r hx29_r hx19_r hx24_r hx22 hx23 hx20 hx21; rfl]
  by_cases hc2 : cap2 = 0
  · subst hc2; simp only [↓reduceIte]; sym_steps to 0x2cc
    apply reaches_perm_from_2nd
    · exact spk_err_free3_at_2cc m slicePtr dqSlice bs physOut slotsOut rb errPtr ptr3 cap3 paCur saCur
        hsp hsp224 hsret_bd hc3_63 hp3_ne hpa_rem hsa_rem hpl hcode hext (spkSavedRegs_step hs) rfl rfl
    · unfold SpkSavedArea; sep_frame
  · simp only [hc2, ↓reduceIte]
    have h63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
    have hc_ne0 : (BitVec.ofNat 64 cap2 == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz; exact hc2 ((ofNat64_eq_zero_iff (by omega)).mp hz)
    sym_steps to 0x2c8
    sym_call (dealloc_no_refund_in_runtime_ctx m ptr2 cap2 paCur saCur hdpl hext.runtimeCtx hext.mallocCtx)
    have hs_call := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›
    apply reaches_perm_from_2nd
    · exact spk_err_free3_at_2cc m slicePtr dqSlice bs physOut slotsOut rb errPtr ptr3 cap3 paCur saCur
        hsp hsp224 hsret_bd hc3_63 hp3_ne hpa_rem hsa_rem hpl hcode hext hs_call rfl rfl
    · unfold SpkSavedArea; sep_frame

set_option maxRecDepth 16384 in
private theorem spk_epilogue_err_at_290 (errPtr : BitVec 64) (rec : SignedPreKeyRecordStructure)
    (paCur saCur : Nat) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat) (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64)
    (herr_nz : errPtr ≠ 0#64) (hpa_rem : physOut ≤ paCur) (hsa_rem : slotsOut ≤ saCur)
    (hpl : CliParsePlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl)
    (hext : CliParseExtDeps onExit pl ctx m) (hs : SpkSavedRegs rb r) (hx1 : r.x1 = errPtr) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x290#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 16 ∗ SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        ptsToUninit (rb.sp - 224#64 + 104#64) 56 ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
        ptsToUninit rb.x0 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs none physOut slotsOut rb) := by
  have hfree_stack : m.freeStackNeed ≤ spkDecodeSubStack m := (spkDecodeSubStack_bounds m).2.2.2.2.2.1
  have hv2b4 := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x2b4
  have hdpl : CliStoresDropPlacement pl := ⟨hpl.runtime, hpl.no_veneers⟩
  dsimp only [SpkSavedArea, SpkFieldsStackOwn]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x1 := errPtr, x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r hx1
    subst hsp_r hx29_r hx19_r hx24_r hx1; rfl]
  sym_bind_regs rOpen
  refine spk_reaches_open_vec m.Block (rb.sp - 224#64 + 16#64) _ (by sep_frame; exact Entails.rfl)
    fun cap1 ptr1 _ hle1 hc1_63 hp1_ne hbd1 => ?_
  refine spk_reaches_open_vec m.Block (rb.sp - 224#64 + 40#64) _ (by sep_frame; exact Entails.rfl)
    fun cap2 ptr2 _ hle2 hc2_63 hp2_ne hbd2 => ?_
  refine spk_reaches_open_vec m.Block (rb.sp - 224#64 + 64#64) _ (by sep_frame; exact Entails.rfl)
    fun cap3 ptr3 _ hle3 hc3_63 hp3_ne hbd3 => ?_
  have hp1 := (ptsToU64_pair_eq (rb.sp - 224#64 + 16#64) (BitVec.ofNat 64 cap1) ptr1).symm
  have hp2 := (ptsToU64_pair_eq (rb.sp - 224#64 + 40#64) (BitVec.ofNat 64 cap2) ptr2).symm
  have hp3 := (ptsToU64_pair_eq (rb.sp - 224#64 + 64#64) (BitVec.ofNat 64 cap3) ptr3).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp1 hp2 hp3
  refine Reaches.mono_pre (by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hp1, Entails.of_eq hp2, Entails.of_eq hp3]; exact Entails.rfl) ?_
  split_seg rb.x0 [16, 72]
  apply reaches_pull_ctx_regs ctx
  sym_steps; sym_branch hcbz_err
  · exfalso; simp only [beq_iff_eq] at hcbz_err; exact herr_nz hcbz_err
  · sym_steps
    refine spk_reaches_clear_vec_buf m.Block ptr1 cap1 rec.publicKey hle1 hbd1 (by sep_frame; exact Entails.rfl) ?_
    refine spk_reaches_clear_vec_buf m.Block ptr2 cap2 rec.privateKey hle2 hbd2 (by sep_frame; exact Entails.rfl) ?_
    refine spk_reaches_clear_vec_buf m.Block ptr3 cap3 rec.signature hle3 hbd3 (by sep_frame; exact Entails.rfl) ?_
    forget_pts (rb.sp - 224#64 + 16#64) (leBytes64 (BitVec.ofNat 64 cap1) ++ leBytes64 ptr1) 16 (by simp [leBytes64])
    forget_pts (rb.sp - 224#64 + 32#64) (leBytes64 (BitVec.ofNat 64 rec.publicKey.length)) 8 (by simp [leBytes64])
    forget_pts (rb.sp - 224#64 + 40#64) (leBytes64 (BitVec.ofNat 64 cap2) ++ leBytes64 ptr2) 16 (by simp [leBytes64])
    forget_pts (rb.sp - 224#64 + 56#64) (leBytes64 (BitVec.ofNat 64 rec.privateKey.length)) 8 (by simp [leBytes64])
    forget_pts (rb.sp - 224#64 + 64#64) (leBytes64 (BitVec.ofNat 64 cap3) ++ leBytes64 ptr3) 16 (by simp [leBytes64])
    forget_pts (rb.sp - 224#64 + 80#64) (leBytes64 (BitVec.ofNat 64 rec.signature.length)) 8 (by simp [leBytes64])
    forget_pts (rb.sp - 224#64 + 88#64) (leBytes64 rec.timestamp) 8 (by simp [leBytes64])
    forget_pts (rb.sp - 224#64 + 96#64) (leBytes32 rec.id) 4 (by simp)
    merge_seg (rb.sp - 224#64) [16, 16, 8, 16, 8, 16, 8, 8, 4, 4, 56]
    apply reaches_pull_ctx_regs ctx
    by_cases hc1 : cap1 = 0
    · subst hc1; simp only [↓reduceIte]; sym_steps to 0x2b8
      apply reaches_perm_from_2nd
      · exact spk_err_free2_at_2b8 m slicePtr dqSlice bs physOut slotsOut rb errPtr ptr2 ptr3 cap2 cap3
          paCur saCur hsp hsp224 hsret_bd hc2_63 hp2_ne hc3_63 hp3_ne hpa_rem hsa_rem
          hpl hcode hext (spkSavedRegs_step hs) rfl rfl rfl rfl
      · unfold SpkSavedArea; sep_frame
    · simp only [hc1, ↓reduceIte]
      have h63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
      have hc_ne0 : (BitVec.ofNat 64 cap1 == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro hz; exact hc1 ((ofNat64_eq_zero_iff (by omega)).mp hz)
      sym_steps to 0x2b4
      sym_call (dealloc_no_refund_in_runtime_ctx m ptr1 cap1 paCur saCur hdpl hext.runtimeCtx hext.mallocCtx)
      have hs_call := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›
      apply reaches_perm_from_2nd
      · exact spk_err_free2_at_2b8 m slicePtr dqSlice bs physOut slotsOut rb errPtr ptr2 ptr3 cap2 cap3
          paCur saCur hsp hsp224 hsret_bd hc2_63 hp2_ne hc3_63 hp3_ne hpa_rem hsa_rem
          hpl hcode hext hs_call rfl rfl rfl rfl
      · unfold SpkSavedArea; sep_frame

set_option maxHeartbeats 400000 in
set_option maxRecDepth 16384 in
private theorem spk_epilogue_ok_at_290 (rec : SignedPreKeyRecordStructure)
    (opt : Option SignedPreKeyRecordStructure) (paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64) (hopt : opt = some rec)
    (hpa_rem : physOut ≤ paCur) (hsa_rem : slotsOut ≤ saCur)
    (hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl)
    (hs : SpkSavedRegs rb r) (hx1 : r.x1 = 0#64) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x290#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 16 ∗ SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        ptsToUninit (rb.sp - 224#64 + 104#64) 56 ∗ ptsToUninit rb.x0 88 ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  subst hopt
  rcases spk_off_eq (rb.sp - 224#64) with ⟨_, _, _, _, _, _, h24_64, h24_80⟩
  dsimp only [SpkSavedArea, SpkFieldsStackOwn, SpkDecodePost]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x1 := 0#64, x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r hx1
    subst hsp_r hx29_r hx19_r hx24_r hx1; rfl]
  refine spk_reaches_materialize_any (rb.sp - 224#64 + 100#64) 4 (by sep_frame; exact Entails.rfl)
    fun pad4 hpad4 => ?_
  sym_bind_regs rOpen
  refine spk_reaches_open_vec m.Block (rb.sp - 224#64 + 16#64) _ (by sep_frame; exact Entails.rfl)
    fun cap1 ptr1 _ hle1 hc1_63 hp1_ne hbd1 => ?_
  refine spk_reaches_open_vec m.Block (rb.sp - 224#64 + 40#64) _ (by sep_frame; exact Entails.rfl)
    fun cap2 ptr2 _ hle2 hc2_63 hp2_ne hbd2 => ?_
  refine spk_reaches_open_vec m.Block (rb.sp - 224#64 + 64#64) _ (by sep_frame; exact Entails.rfl)
    fun cap3 ptr3 _ hle3 hc3_63 hp3_ne hbd3 => ?_
  have hp1 := (ptsToU64_pair_eq (rb.sp - 224#64 + 16#64) (BitVec.ofNat 64 cap1) ptr1).symm
  have hp2 := (ptsToU64_pair_eq (rb.sp - 224#64 + 40#64) (BitVec.ofNat 64 cap2) ptr2).symm
  have hp3 := (ptsToU64_pair_eq (rb.sp - 224#64 + 64#64) (BitVec.ofNat 64 cap3) ptr3).symm
  have hp80 := (ptsToU64_pair_eq (rb.sp - 224#64 + 80#64) (BitVec.ofNat 64 rec.signature.length) rec.timestamp).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp1 hp2 hp3 hp80
  have hp96 : (ptsToU32 (rb.sp - 224#64 + 96#64) .full rec.id ∗ ptsTo (rb.sp - 224#64 + 100#64) .full pad4) =
      ptsTo (rb.sp - 224#64 + 96#64) .full (leBytes32 rec.id ++ pad4) := by
    have h := ptsTo_append (addr := rb.sp - 224#64 + 96#64) (dq := .full)
      (bs1 := leBytes32 rec.id) (bs2 := pad4) (by simp [hpad4])
    rw [show (leBytes32 rec.id).length = 4 by simp, show (rb.sp - 224#64 + 96#64) + 4#64 = rb.sp - 224#64 + 100#64 by bv_omega] at h
    exact h.symm
  refine Reaches.mono_pre (by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hp1, Entails.of_eq hp2, Entails.of_eq hp3, Entails.of_eq hp80, Entails.of_eq hp96]
    exact Entails.rfl) ?_
  split_seg rb.x0 [16, 16, 16, 16, 16, 8]
  apply reaches_pull_ctx_regs ctx
  sym_steps
  forget_pts (rb.sp - 224#64 + 16#64) (leBytes64 (BitVec.ofNat 64 cap1) ++ leBytes64 ptr1) 16 (by simp [leBytes64])
  forget_pts (rb.sp - 224#64 + 32#64) (leBytes64 (BitVec.ofNat 64 rec.publicKey.length)) 8 (by simp [leBytes64])
  forget_pts (rb.sp - 224#64 + 40#64) (leBytes64 (BitVec.ofNat 64 cap2) ++ leBytes64 ptr2) 16 (by simp [leBytes64])
  forget_pts (rb.sp - 224#64 + 56#64) (leBytes64 (BitVec.ofNat 64 rec.privateKey.length)) 8 (by simp [leBytes64])
  forget_pts (rb.sp - 224#64 + 64#64) (leBytes64 (BitVec.ofNat 64 cap3) ++ leBytes64 ptr3) 16 (by simp [leBytes64])
  forget_pts (rb.sp - 224#64 + 80#64) (leBytes64 (BitVec.ofNat 64 rec.signature.length) ++ leBytes64 rec.timestamp) 16 (by simp [leBytes64])
  forget_pts (rb.sp - 224#64 + 96#64) (leBytes32 rec.id ++ pad4) 8 (by simp [hpad4])
  merge_seg (rb.sp - 224#64) [16, 16, 8, 16, 8, 16, 16, 8, 56]
  apply reaches_pull_ctx_regs ctx
  sym_stack_free; sym_bind_regs rEnd
  refine AtomSep.Reaches.ret (Q := fun _ =>
    StackBelow rb.sp (224 + spkDecodeSubStack m) ∗
    (SignedPreKeyDecodeResultOwn m.Block rb.x0 (some rec) ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physOut slotsOut))
    rfl (spk_csp_of_epilogue (rEnd := rEnd) hs) ?_
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  have hx9_rt : leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice (leBytes32 rec.id ++ pad4) 0 8) 0) =
      leBytes32 rec.id ++ pad4 := by
    have hl8 : (leBytes32 rec.id ++ pad4).length = 8 := by simp [hpad4]
    rw [AtomSep.Pure.readSlice_zero_exact hl8, AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.drop_zero]; exact List.take_of_length_le (Nat.le_of_eq hl8)
  rw [Nat.add_comm (spkDecodeSubStack m) 224,
    AtomSep.Pure.leBytes128_append rec.timestamp (BitVec.ofNat 64 rec.signature.length), hx9_rt]
  have hs0 := ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 cap1) ptr1
  have hs16 := ptsToU64_pair_eq (rb.x0 + 16#64) (BitVec.ofNat 64 rec.publicKey.length) (BitVec.ofNat 64 cap2)
  have hs32 := ptsToU64_pair_eq (rb.x0 + 32#64) ptr2 (BitVec.ofNat 64 rec.privateKey.length)
  have hs48 := ptsToU64_pair_eq (rb.x0 + 48#64) (BitVec.ofNat 64 cap3) ptr3
  have hs64 := ptsToU64_pair_eq (rb.x0 + 64#64) (BitVec.ofNat 64 rec.signature.length) rec.timestamp
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs16 hs32 hs48 hs64
  have hs80 : ptsTo (rb.x0 + 80#64) .full (leBytes32 rec.id ++ pad4) =
      (ptsToU32 (rb.x0 + 80#64) .full rec.id ∗ ptsTo (rb.x0 + 84#64) .full pad4) := by
    have h := ptsTo_append (addr := rb.x0 + 80#64) (dq := .full) (bs1 := leBytes32 rec.id) (bs2 := pad4) (by simp [hpad4])
    rwa [show (leBytes32 rec.id).length = 4 by simp, show (rb.x0 + 80#64) + 4#64 = rb.x0 + 84#64 by bv_omega] at h
  rw [hs0, hs16, hs32, hs48, hs64, hs80]
  have hv1 := pack_rustVecU8 m.Block rb.x0 ptr1 cap1 rec.publicKey (by omega) hle1 hc1_63 hp1_ne hbd1
  have hv2 := pack_rustVecU8 m.Block (rb.x0 + 24#64) ptr2 cap2 rec.privateKey (by bv_omega) hle2 hc2_63 hp2_ne hbd2
  have hv3 := pack_rustVecU8 m.Block (rb.x0 + 48#64) ptr3 cap3 rec.signature (by bv_omega) hle3 hc3_63 hp3_ne hbd3
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv2 hv3
  have hrec_pack :
      (RustVecU8Own m.Block rb.x0 .full rec.publicKey ∗
       RustVecU8Own m.Block (rb.x0 + 24#64) .full rec.privateKey ∗
       RustVecU8Own m.Block (rb.x0 + 48#64) .full rec.signature ∗
       ptsToU64 (rb.x0 + 72#64) .full rec.timestamp ∗ ptsToU32 (rb.x0 + 80#64) .full rec.id ∗
       ptsTo (rb.x0 + 84#64) .full pad4) ⊢ SignedPreKeyDecodeResultOwn m.Block rb.x0 (some rec) := by
    unfold SignedPreKeyDecodeResultOwn SignedPreKeyRecordStructureOwn
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    exact pure_sepConj_intro_left ⟨hsret_bd, hpad4⟩ Entails.rfl
  sep_rw [hv1, hv2, hv3, hrec_pack, m.Heap_mono hpa_rem hsa_rem]; sep_frame

set_option maxRecDepth 16384 in
private theorem spk_push_err_at_288 (errPtr msgPtr fieldPtr fieldLen : BitVec 64)
    (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (paCur saCur : Nat) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat) (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64)
    (hopt : opt = none) (hpa_push : IO_STEP_PHYS ≤ paCur) (hsa_push : IO_STEP_SLOTS ≤ saCur)
    (hpa_rem : physOut ≤ paCur - IO_STEP_PHYS) (hsa_rem : slotsOut ≤ saCur - IO_STEP_SLOTS)
    (hpl : CliParsePlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl)
    (hext : CliParseExtDeps onExit pl ctx m) (hs : SpkSavedRegs rb r)
    (hx0 : r.x0 = rb.sp - 224#64 + 112#64) (hx1 : r.x1 = msgPtr) (hx2 : r.x2 = 27#64)
    (hx3 : r.x3 = fieldPtr) (hx4 : r.x4 = fieldLen) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x288#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 16 ∗ SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        ptsToUninit (rb.sp - 224#64 + 104#64) 8 ∗ ptsToU64 (rb.sp - 224#64 + 112#64) .full errPtr ∗
        ptsToUninit (rb.sp - 224#64 + 120#64) 40 ∗ CliProstDecodeErr0Own m.Block errPtr ∗
        ptsToUninit rb.x0 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  subst hopt
  have hpa_after : physOut ≤ prostPushPhysAfter 0 0 paCur := by
    have hp : prostPushPhysAfter 0 0 paCur = paCur - 137216 := by
      unfold prostPushPhysAfter prostGrowPhysAfter prostRawVecGrowOneCap
      simp only [Nat.lt_irrefl, ↓reduceIte]; rw [show mallocPhysCost (32 * Nat.max 4 (2 * 0)) = 137216 by decide]
    rw [hp]; exact Nat.le_trans hpa_rem (Nat.sub_le_sub_left (by decide) paCur)
  have hsa_after : slotsOut ≤ prostPushSlotsAfter 0 0 saCur := by
    have hs0 : prostPushSlotsAfter 0 0 saCur = saCur - 32 := by
      unfold prostPushSlotsAfter prostGrowSlotsAfter prostRawVecGrowOneCap
      simp only [Nat.lt_irrefl, ↓reduceIte]; rw [show mallocSlotsCost (32 * Nat.max 4 (2 * 0)) = 32 by decide]
    rw [hs0]; exact Nat.le_trans hsa_rem (Nat.sub_le_sub_left (by decide) saCur)
  have hpush_stack : 176 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ spkDecodeSubStack m :=
    (spkDecodeSubStack_bounds m).2.2.2.2.1
  have hv288 := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x288
  have hoff48 := (spk_off_eq (rb.sp - 224#64)).2.1
  dsimp only [SpkSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := rb.sp - 224#64 + 112#64, x1 := msgPtr, x2 := 27#64, x3 := fieldPtr, x4 := fieldLen,
      x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64, x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r hx0 hx1 hx2 hx3 hx4
    subst hsp_r hx29_r hx19_r hx24_r hx0 hx1 hx2 hx3 hx4; rfl]
  sym_open_inv [CliProstDecodeErr0Own] as ⟨kindBytes, hkind⟩
  let entry : ProstStackEntry := ⟨msgPtr, 27#64, fieldPtr, fieldLen⟩
  have hbud : ProstPushBudgetOk 0 ([] : List ProstStackEntry).length paCur saCur := by
    unfold ProstPushBudgetOk prostRawVecGrowOneCap ProstGrowBudgetOk
    simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte]
    have hc128 : mallocPhysCost (32 * Nat.max 4 (2 * 0)) = 137216 ∧
        mallocSlotsCost (32 * Nat.max 4 (2 * 0)) = 32 := by decide
    rw [hc128.1, hc128.2]; exact ⟨by decide, Nat.le_trans (by decide) hpa_push, Nat.le_trans (by decide) hsa_push⟩
  sym_call (hext.wire.prost_err_push_ok (rb.sp - 224#64 + 112#64) .full errPtr kindBytes 0 [] entry paCur saCur)
  have hs_call := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›
  refine Reaches.mono_pre (by sep_rw [prostDecodeErrorInner_peek_nz m.Block errPtr kindBytes (prostPushCapAfter 0 0) [entry]]; exact Entails.rfl) ?_
  sym_open_inv as ⟨herr_nz⟩
  sep_rw [prostDecodeErrorBox4_of_inner (block := m.Block) (boxPtr := errPtr) (es := [entry]) hkind (by decide : prostPushCapAfter 0 0 ≤ 4)]
  sym_steps
  forget_pts (rb.sp - 224#64 + 112#64) (leBytes64 errPtr) 8 (by simp [leBytes64])
  merge_seg (rb.sp - 224#64 + 104#64) [8, 8, 40]
  apply reaches_pull_ctx_regs ctx
  apply reaches_perm_from_2nd
  · exact spk_epilogue_err_at_290 m slicePtr dqSlice bs physOut slotsOut rb errPtr rec
      (prostPushPhysAfter 0 0 paCur) (prostPushSlotsAfter 0 0 saCur) hsp hsp224 hsret_bd herr_nz
      hpa_after hsa_after hpl hcode hext (spkSavedRegs_step hs_call) rfl
  · unfold SpkSavedArea; sep_frame

set_option maxRecDepth 16384 in
private theorem spk_from_err_at_174 (kindWord : BitVec 64) (k : Nat) (tail40 : List (BitVec 8))
    (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure) (paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64) (hopt : opt = none) (hk11 : k < 11)
    (hkw : kindWord = speTagBaseWord + BitVec.ofNat 64 k) (htail40 : tail40.length = 40)
    (hpa_from : IO_STEP_PHYS ≤ paCur) (hsa_from : IO_STEP_SLOTS ≤ saCur)
    (hpa_rem : physOut ≤ paCur - IO_STEP_PHYS) (hsa_rem : slotsOut ≤ saCur - IO_STEP_SLOTS)
    (hpl : CliParsePlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl)
    (hext : CliParseExtDeps onExit pl ctx m) (hs : SpkSavedRegs rb r) (hx8 : r.x8 = kindWord) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x174#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 16 ∗ SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        ptsToUninit (rb.sp - 224#64 + 104#64) 8 ∗ ptsToUninit (rb.sp - 224#64 + 112#64) 8 ∗
        ptsTo (rb.sp - 224#64 + 120#64) .full tail40 ∗ ptsToUninit rb.x0 88 ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  subst hopt
  have hpa72 : mallocPhysCost 72 ≤ paCur := Nat.le_trans (by decide) hpa_from
  have hsa72 : mallocSlotsCost 72 ≤ saCur := Nat.le_trans (by decide) hsa_from
  have hpa_after : physOut ≤ paCur - mallocPhysCost 72 := Nat.le_trans hpa_rem (Nat.sub_le_sub_left (by decide) paCur)
  have hsa_after : slotsOut ≤ saCur - mallocSlotsCost 72 := Nat.le_trans hsa_rem (Nat.sub_le_sub_left (by decide) saCur)
  have hsp0_224 := spk_sub224_bound hsp224
  have hfrom_stack : 32 + m.mallocStackNeed ≤ spkDecodeSubStack m := (spkDecodeSubStack_bounds m).2.2.2.1
  have hv17c := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x17c
  have hoff48 := (spk_off_eq (rb.sp - 224#64)).2.1
  dsimp only [SpkSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x8 := kindWord, x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r hx8
    subst hsp_r hx29_r hx19_r hx24_r hx8; rfl]
  sym_steps to 0x17c
  have h112_bd : (rb.sp - 224#64 + 112#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hcomb := pack_ptsTo_u64_tail (rb.sp - 224#64 + 112#64) kindWord tail40 (by simp [htail40])
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcomb
  sep_rw [Entails.of_eq hcomb]
  have hlen48 : (leBytes64 kindWord ++ tail40).length = 48 := by simp [leBytes64, htail40]
  sym_call (hext.wire.prost_err_from_ok (rb.sp - 224#64 + 112#64) .full (leBytes64 kindWord ++ tail40) paCur saCur)
  have hs_call := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›
  sym_bind_regs rFrom
  have hkind_ok := prostKindNonOwning_of_word tail40 htail40 hk11 hkw
  refine Reaches.mono_pre (by sep_rw [prostDecodeErrorInner_peek_nz m.Block rFrom.x0 (leBytes64 kindWord ++ tail40) 0 []]; exact Entails.rfl) ?_
  sym_open_inv as ⟨herr_nz⟩
  sep_rw [prostDecodeErrorBox4_of_inner (block := m.Block) (boxPtr := rFrom.x0) (cap := 0) (es := []) hkind_ok (by decide)]
  sym_steps to 0x290
  forget_pts (rb.sp - 224#64 + 112#64) (leBytes64 kindWord ++ tail40) 48 hlen48
  merge_seg (rb.sp - 224#64 + 104#64) [8, 48]
  apply reaches_pull_ctx_regs ctx
  apply reaches_perm_from_2nd
  · exact spk_epilogue_err_at_290 m slicePtr dqSlice bs physOut slotsOut rb rFrom.x0 rec
      (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) hsp hsp224 hsret_bd herr_nz
      hpa_after hsa_after hpl hcode hext (spkSavedRegs_step hs_call) rfl
  · unfold SpkSavedArea; sep_frame

private theorem spk_after_field_at_5c (rec' : SignedPreKeyRecordStructure)
    (opt : Option SignedPreKeyRecordStructure) (nextBs : List (BitVec 8))
    (curLen paNext saNext : Nat) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat) (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP) (hlt : nextBs.length < curLen) (hle_bs : nextBs.length ≤ bs.length)
    (hdrop : nextBs = bs.drop (bs.length - nextBs.length))
    (hopt : opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs)
    (hpa_next : spkLoopPhys (spkDecodeSteps nextBs.length rec' nextBs) ≤ paNext)
    (hsa_next : spkLoopSlots (spkDecodeSteps nextBs.length rec' nextBs) ≤ saNext)
    (hpa_rem : physOut ≤ paNext - spkLoopPhys (spkDecodeSteps nextBs.length rec' nextBs))
    (hsa_rem : slotsOut ≤ saNext - spkLoopSlots (spkDecodeSteps nextBs.length rec' nextBs))
    (hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl)
    (ih : SpkLoopIH ctx m slicePtr dqSlice bs opt curLen physOut slotsOut rb) (hs : SpkSavedRegs rb r) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x5c#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec' ∗
        CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs ∗
        ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗ ptsToUninit rb.x0 88 ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap paNext saNext)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  have hoff56 := (spk_off_eq (rb.sp - 224#64)).1
  dsimp only [SpkSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64, x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r; subst hsp_r hx29_r hx19_r hx24_r; rfl]
  sym_open_inv [CliProstBufCursorOwn] as ⟨hbpp_bd, hsl_bd, hnext_bd⟩
  sym_steps; sym_branch hcbz_rem
  · have hlen0 : nextBs.length = 0 := by
      simp only [beq_iff_eq] at hcbz_rem; have ht := congrArg BitVec.toNat hcbz_rem
      unfold FILE_CAP at hbs_cap
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nextBs.length < 2 ^ 64)] at ht
    have hnil : nextBs = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hnil
    sym_steps to 0x290
    refine forget_cursor_and_slice (rb.sp - 224#64) _ _ (by sep_frame; exact Entails.rfl) ?_
    merge_seg (rb.sp - 224#64 + 104#64) [8, 48]
    apply reaches_pull_ctx_regs ctx
    apply reaches_perm_from_2nd
    · exact spk_epilogue_ok_at_290 m slicePtr dqSlice bs physOut slotsOut rb rec' opt paNext saNext
        hsp hsp224 hsret_bd hopt (by omega) (by omega) hcode (spkSavedRegs_step hs) rfl
    · unfold SpkSavedArea; sep_frame
  · have hpos : 1 ≤ nextBs.length := by
      by_contra h0
      have hz : nextBs.length = 0 := by omega
      rw [hz] at hcbz_rem; simp at hcbz_rem
    have hpack_cur :
        (ptsToU64 (rb.sp - 224#64 + 104#64) .full (rb.sp - 224#64) ∗
         ptsToU64 (rb.sp - 224#64) .full (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) ∗
         ptsToU64 (rb.sp - 224#64 + 8#64) .full (BitVec.ofNat 64 nextBs.length)) ⊢
        CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs :=
      pure_sepConj_intro_left ⟨hbpp_bd, hsl_bd, hnext_bd⟩ Entails.rfl
    apply reaches_perm_from_2nd
    · exact ih nextBs rec' paNext saNext hlt hpos hle_bs hdrop hopt
        hpa_next hsa_next hpa_rem hsa_rem _ (spkSavedRegs_step hs)
    · unfold SpkSavedArea; sep_rw [hpack_cur]; sep_frame

private theorem spk_from_and_push_at_260 (kindBytes : List (BitVec 8))
    (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (paCur saCur : Nat) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat) (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64)
    (hopt : opt = none) (hkind : ProstKindNonOwning kindBytes)
    (hpa_in : 2 * IO_STEP_PHYS ≤ paCur) (hsa_in : 2 * IO_STEP_SLOTS ≤ saCur)
    (hpa_rem : physOut ≤ paCur - 2 * IO_STEP_PHYS) (hsa_rem : slotsOut ≤ saCur - 2 * IO_STEP_SLOTS)
    (hpl : CliParsePlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl)
    (hext : CliParseExtDeps onExit pl ctx m) (hs : SpkSavedRegs rb r) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x260#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 16 ∗ SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        ptsToUninit (rb.sp - 224#64 + 104#64) 8 ∗ ptsTo (rb.sp - 224#64 + 112#64) .full kindBytes ∗
        ptsToUninit rb.x0 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  have hsp0_224 := spk_sub224_bound hsp224
  have hfrom_stack : 32 + m.mallocStackNeed ≤ spkDecodeSubStack m := (spkDecodeSubStack_bounds m).2.2.2.1
  have hv264 := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x264
  have hoff48 := (spk_off_eq (rb.sp - 224#64)).2.1
  dsimp only [SpkSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64, x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r; subst hsp_r hx29_r hx19_r hx24_r; rfl]
  sym_steps to 0x264
  have h112_bd : (rb.sp - 224#64 + 112#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hm72 : mallocPhysCost 72 ≤ IO_STEP_PHYS ∧ mallocSlotsCost 72 ≤ IO_STEP_SLOTS := by decide
  have hpa72 : mallocPhysCost 72 ≤ paCur := by have := hm72.1; omega
  have hsa72 : mallocSlotsCost 72 ≤ saCur := by have := hm72.2; omega
  have hkind_len : kindBytes.length = 48 := hkind.1
  sym_call (hext.wire.prost_err_from_ok (rb.sp - 224#64 + 112#64) .full kindBytes paCur saCur)
  have hs_call := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›
  sym_bind_regs rFrom
  sep_rw [cliProstDecodeErr0Own_of_inner m.Block rFrom.x0 kindBytes hkind]
  forget_pts (rb.sp - 224#64 + 112#64) kindBytes 48 hkind.1
  split_seg (rb.sp - 224#64 + 112#64) [8, 40]
  apply reaches_pull_ctx_regs ctx
  sym_steps to 0x288
  apply reaches_perm_from_2nd
  · exact spk_push_err_at_288 m slicePtr dqSlice bs physOut slotsOut rb rFrom.x0
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_5Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_10Atom.id) 9#64
      rec opt (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
      hsp hsp224 hsret_bd hopt (by have := hm72.1; omega) (by have := hm72.2; omega)
      (by have := hm72.1; omega) (by have := hm72.2; omega)
      hpl hcode hext (spkSavedRegs_step hs_call) hoff48 rfl rfl rfl rfl
  · unfold SpkSavedArea ptsToU64; sep_frame

private theorem spk_branch_bytes_tag_ok (which : SpkBytesField) (wt : WireType)
    (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (rest : List (BitVec 8)) (curLen curSteps paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64) (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP) (hsteps_pos : 1 ≤ curSteps)
    (hrest_lt : rest.length < curLen) (hrest_le : rest.length ≤ bs.length)
    (hrest_drop : rest = bs.drop (bs.length - rest.length))
    (hopt_step : match SignedPreKeyRecordStructure.mergeField rec (spkBytesTagNum which) wt rest with
      | none => opt = none
      | some (rec', nextBs) =>
        opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs ∧
          spkDecodeSteps nextBs.length rec' nextBs + 1 ≤ curSteps)
    (hpa_cur : spkLoopPhys curSteps ≤ paCur) (hsa_cur : spkLoopSlots curSteps ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys curSteps) (hsa_rem : slotsOut ≤ saCur - spkLoopSlots curSteps)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl) (hext : CliParseExtDeps onExit pl ctx m)
    (ih : SpkLoopIH ctx m slicePtr dqSlice bs opt curLen physOut slotsOut rb)
    (hs : SpkSavedRegs rb r) (hx0_wt : r.x0.truncate 8 = BitVec.ofNat 8 wt.toNat) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + spkBytesEntryOff which)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗ SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
        ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗ ptsToUninit rb.x0 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hv54 := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x54
  have hvf4 := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0xf4
  have hv108 := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x108
  have hbm_stack : 224 + cliBytesMergeSubStack m ≤ spkDecodeSubStack m := by
    have hb2 := (spkDecodeSubStack_bounds m).2.1; unfold cliBytesMergeSubStack; omega
  rcases spk_off_eq (rb.sp - 224#64) with ⟨hoff56, hoff48, _, _, h24_24, h24_48, _, _⟩
  obtain ⟨hstep_le, hmax_le⟩ := spkBytesMergeStepPhys_le_two_ioStep (Nat.le_trans hrest_le hbs_cap)
  rcases spk_bm_budget hstep_le hsteps_pos hpa_cur hsa_cur hpa_rem hsa_rem with
    ⟨hpa_bm, hsa_bm, hpa_e1, hsa_e1, hpa_e2, hsa_e2, hnext_bud⟩
  have hr62 : rest.length < 2 ^ 62 := by unfold FILE_CAP at hbs_cap; omega
  have hsplit_bs := ptsTo_split_at_drop (dq := dqSlice) hslice_bd hrest_le hrest_drop
  dsimp only [SpkSavedArea, SpkFieldsStackOwn]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64, x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r; subst hsp_r hx29_r hx19_r hx24_r; rfl]
  rw [hsplit_bs]
  have hmerge_eq : SignedPreKeyRecordStructure.mergeField rec (spkBytesTagNum which) wt rest =
      (mergeBytes wt rest).map fun (v, r') => (spkBytesFieldSet rec v which, r') := by cases which <;> rfl
  have hcont : ∀ (rBm : MachineRegs) (hs_bm : SpkSavedRegs rb rBm),
      Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id +
          match which with | .pubKey => 0xf8#64 | .privKey => 0x58#64 | .sig => 0x10c#64)
        (ctx ∗ regsOwn rBm ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
          ptsTo slicePtr dqSlice (bs.take (bs.length - rest.length)) ∗
          ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗ ptsToUninit rb.x0 88 ∗
          ptsToU32 (rb.sp - 224#64 + 96#64) .full rec.id ∗
          ptsToU64 (rb.sp - 224#64 + 88#64) .full rec.timestamp ∗ ptsToUninit (rb.sp - 224#64 + 100#64) 4 ∗
          (match which with
            | .pubKey => RustVecU8Own m.Block (rb.sp - 224#64 + 40#64) .full rec.privateKey ∗
                RustVecU8Own m.Block (rb.sp - 224#64 + 64#64) .full rec.signature
            | .privKey => RustVecU8Own m.Block (rb.sp - 224#64 + 16#64) .full rec.publicKey ∗
                RustVecU8Own m.Block (rb.sp - 224#64 + 64#64) .full rec.signature
            | .sig => RustVecU8Own m.Block (rb.sp - 224#64 + 16#64) .full rec.publicKey ∗
                RustVecU8Own m.Block (rb.sp - 224#64 + 40#64) .full rec.privateKey) ∗
          (match mergeBytes wt rest with
            | some (valBs, nextBs) =>
              ⌜rBm.x0 = 0#64⌝ ∗
              RustVecU8Own m.Block (rb.sp - 224#64 + spkBytesFieldOff which) .full valBs ∗
              CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
                (slicePtr + BitVec.ofNat 64 (bs.length - rest.length + (rest.length - nextBs.length))) nextBs ∗
              ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest ∗
              m.Heap (paCur - 2 * bytesMergeStepPhys (Nat.max 72 (2 * rest.length))) (saCur - 72)
            | none =>
              RustVecU8Own m.Block (rb.sp - 224#64 + spkBytesFieldOff which) .full (spkBytesFieldGet rec which) ∗
              ptsToU64 (rb.sp - 224#64 + 104#64) .full (rb.sp - 224#64) ∗ ptsToUninit (rb.sp - 224#64) 16 ∗
              ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest ∗
              CliProstDecodeErr0Own m.Block rBm.x0 ∗
              m.Heap (paCur - 2 * bytesMergeStepPhys (Nat.max 72 (2 * rest.length))) (saCur - 72)))
        (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
    intro rBm hs_bm
    have hsp_b := hs_bm.1; have hx29_b := hs_bm.2.1; have hx19_b := hs_bm.2.2.1; have hx24_b := hs_bm.2.2.2.1
    cases hm : mergeBytes wt rest with
    | some p =>
      rcases p with ⟨valBs, nextBs⟩
      rw [hmerge_eq, hm] at hopt_step; dsimp only [Option.map] at hopt_step ⊢
      sep_rw [Entails.of_eq hsplit_bs.symm]
      obtain ⟨_, hnext1, hnext_drop⟩ := mergeBytes_some_suffix hm
      obtain ⟨hn_le_bs, hn_drop_bs⟩ := drop_chain hrest_le hrest_drop (by omega) hnext_drop
      sym_open_inv as ⟨hx0_0⟩
      rw [show bs.length - rest.length + (rest.length - nextBs.length) = bs.length - nextBs.length by omega]
      rcases hnext_bud _ hopt_step.2 with ⟨hpa_n, hsa_n, hpa_rn, hsa_rn⟩
      cases which <;> dsimp only [spkBytesFieldOff, spkBytesFieldSet] at hopt_step hpa_n hsa_n hpa_rn hsa_rn ⊢ <;>
        (sym_branch hbr
         all_goals first
           | (exfalso; rw [hx0_0] at hbr; simp at hbr; done)
           | (apply reaches_perm_from_2nd
              · exact spk_after_field_at_5c m slicePtr dqSlice bs physOut slotsOut rb _ opt nextBs curLen
                  (paCur - 2 * bytesMergeStepPhys (Nat.max 72 (2 * rest.length))) (saCur - 72)
                  hsp hsp224 hsret_bd hbs_cap (by omega) hn_le_bs hn_drop_bs hopt_step.1
                  hpa_n hsa_n hpa_rn hsa_rn hcode ih (spkSavedRegs_step hs_bm hsp_b hx29_b hx19_b hx24_b)
              · unfold SpkSavedArea SpkFieldsStackOwn; sep_frame))
    | none =>
      rw [hmerge_eq, hm] at hopt_step; dsimp only [Option.map] at hopt_step ⊢
      have hrBm_eq : rBm = { rBm with
          x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64, x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } := by
        cases rBm; dsimp at hsp_b hx29_b hx19_b hx24_b; subst hsp_b hx29_b hx19_b hx24_b; rfl
      conv => arg 3; arg 2; arg 1; rw [hrBm_eq]
      sep_rw [Entails.of_eq hsplit_bs.symm]
      refine Reaches.mono_pre (by sep_rw [cliProstDecodeErr0Own_peek_nz m.Block rBm.x0]; exact Entails.rfl) ?_
      sym_open_inv as ⟨herr_nz⟩
      cases which <;> dsimp only [spkBytesFieldOff, spkBytesFieldGet] at ⊢ <;>
        (sym_branch hbr
         all_goals first
           | (exfalso; simp only [bne_eq_false_iff_eq, beq_iff_eq] at hbr; exact herr_nz hbr)
           | (split_seg (rb.sp - 224#64 + 112#64) [8, 40]
              forget_pts (rb.sp - 224#64 + 104#64) (leBytes64 (rb.sp - 224#64)) 8 (by simp [leBytes64])
              apply reaches_pull_ctx_regs ctx
              sym_steps to 0x288
              apply reaches_perm_from_2nd
              · exact spk_push_err_at_288 m slicePtr dqSlice bs physOut slotsOut rb rBm.x0
                  (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_5Atom.id) _ _ rec opt
                  (paCur - 2 * bytesMergeStepPhys (Nat.max 72 (2 * rest.length))) (saCur - 72)
                  hsp hsp224 hsret_bd hopt_step hpa_e1 hsa_e1 hpa_e2 hsa_e2
                  hpl hcode hext (spkSavedRegs_step hs_bm) hoff48 rfl rfl rfl rfl
              · unfold SpkSavedArea SpkFieldsStackOwn ptsToU64; sep_frame))
  cases which <;> dsimp only [spkBytesEntryOff, spkBytesFieldOff, spkBytesFieldGet] at hcont ⊢
  · sym_steps to 0xf4
    sym_call (cli_prost_bytes_merge_atom_ok m wt (rb.sp - 224#64 + 16#64) (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
      (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rec.publicKey rest paCur saCur hpl hctx hext)
    have hcs_bm := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›
    sym_bind_regs rBm
    exact Reaches.mono_pre (by cases mergeBytes wt rest <;> (dsimp only; unfold SpkSavedArea; sep_perm))
      (hcont rBm hcs_bm)
  · sym_steps to 0x54
    sym_call (cli_prost_bytes_merge_atom_ok m wt (rb.sp - 224#64 + 40#64) (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
      (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rec.privateKey rest paCur saCur hpl hctx hext)
    have hcs_bm := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›
    sym_bind_regs rBm
    exact Reaches.mono_pre (by cases mergeBytes wt rest <;> (dsimp only; unfold SpkSavedArea; sep_perm))
      (hcont rBm hcs_bm)
  · sym_steps to 0x108
    sym_call (cli_prost_bytes_merge_atom_ok m wt (rb.sp - 224#64 + 64#64) (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
      (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rec.signature rest paCur saCur hpl hctx hext)
    have hcs_bm := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›
    sym_bind_regs rBm
    exact Reaches.mono_pre (by cases mergeBytes wt rest <;> (dsimp only; unfold SpkSavedArea; sep_perm))
      (hcont rBm hcs_bm)

set_option maxHeartbeats 400000 in
private theorem spk_branch_tag1_at_114 (wt : WireType) (rec : SignedPreKeyRecordStructure)
    (opt : Option SignedPreKeyRecordStructure) (rest : List (BitVec 8))
    (curLen curSteps paCur saCur : Nat) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat) (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64)
    (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64) (hbs_cap : bs.length ≤ FILE_CAP)
    (hrest_lt : rest.length < curLen) (hrest_le : rest.length ≤ bs.length)
    (hrest_drop : rest = bs.drop (bs.length - rest.length))
    (hopt_step : match SignedPreKeyRecordStructure.mergeField rec 1 wt rest with
      | none => opt = none
      | some (rec', nextBs) =>
        opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs ∧
          spkDecodeSteps nextBs.length rec' nextBs + 1 ≤ curSteps)
    (hpa_cur : spkLoopPhys curSteps ≤ paCur) (hsa_cur : spkLoopSlots curSteps ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys curSteps) (hsa_rem : slotsOut ≤ saCur - spkLoopSlots curSteps)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl) (hext : CliParseExtDeps onExit pl ctx m)
    (ih : SpkLoopIH ctx m slicePtr dqSlice bs opt curLen physOut slotsOut rb)
    (hs : SpkSavedRegs rb r) (hx0_wt : r.x0 = BitVec.ofNat 64 wt.toNat) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x114#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗ SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
        ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗ ptsToUninit rb.x0 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hsp0_224 := spk_sub224_bound hsp224
  have hv11c := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x11c
  have hv1e4 := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x1e4
  have hdv_stack : 160 + m.mallocStackNeed ≤ spkDecodeSubStack m := by have h := (spkDecodeSubStack_bounds m).2.2.1; omega
  have hfrom_stack : 32 + m.mallocStackNeed ≤ spkDecodeSubStack m := (spkDecodeSubStack_bounds m).2.2.2.1
  rcases spk_off_eq (rb.sp - 224#64) with ⟨hoff56, hoff48, hoff40, hoff39, _, _, _, _⟩
  dsimp only [SpkSavedArea, SpkFieldsStackOwn]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := BitVec.ofNat 64 wt.toNat, x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r hx0_wt; subst hsp_r hx29_r hx19_r hx24_r hx0_wt; rfl]
  sym_branch hcbnz_wt
  · have hwt_ne : wt ≠ .varint := by intro heq; subst heq; simp [WireType.toNat] at hcbnz_wt
    have hopt_none : opt = none := by
      dsimp only [SignedPreKeyRecordStructure.mergeField, mergeUint32] at hopt_step; simp [hwt_ne] at hopt_step; exact hopt_step
    sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
    refine forget_cursor_and_slice (rb.sp - 224#64) _ _ (by sep_frame; exact Entails.rfl) ?_
    split_seg (rb.sp - 224#64 + 112#64) [8, 1, 1, 38]
    sym_steps to 0x1e4
    refine spk_reaches_materialize_any (rb.sp - 224#64 + 122#64) 38 (by sep_frame; exact Entails.rfl)
      fun pad38 hpad38 => ?_
    have h112_bd : (rb.sp - 224#64 + 112#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
    let bActual := (BitVec.ofNat 64 wt.toNat).truncate 8
    let kindBs := leBytes64 0x8000000000000006#64 ++ ([bActual] ++ ([0#8] ++ pad38))
    have hcomb := pack_kind_u64_u8_u8_tail (rb.sp - 224#64 + 112#64) 0x8000000000000006#64 bActual 0#8 pad38 hpad38
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcomb
    sep_rw [Entails.of_eq hcomb]
    rcases spk_step1_budget hpa_cur hsa_cur hpa_rem hsa_rem with
      ⟨_, _, _, _, hpa72, hsa72, hpa_p1, hsa_p1, hpa_p2, hsa_p2, _, _, _⟩
    have hkind_len : kindBs.length = 48 := by simp [kindBs, leBytes64, hpad38]
    sym_call (hext.wire.prost_err_from_ok (rb.sp - 224#64 + 112#64) .full kindBs paCur saCur)
    have hs_f := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›
    sym_bind_regs rFrom
    have hkind_ok : ProstKindNonOwning kindBs :=
      prostKindNonOwning_of_word ([bActual] ++ ([0#8] ++ pad38)) (by simp [hpad38]) (k := 6) (by decide) rfl
    sep_rw [cliProstDecodeErr0Own_of_inner m.Block rFrom.x0 kindBs hkind_ok]
    forget_pts (rb.sp - 224#64 + 112#64) kindBs 48 hkind_ok.1
    split_seg (rb.sp - 224#64 + 112#64) [8, 40]
    apply reaches_pull_ctx_regs ctx
    sym_steps to 0x288
    apply reaches_perm_from_2nd
    · exact spk_push_err_at_288 m slicePtr dqSlice bs physOut slotsOut rb rFrom.x0
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_5Atom.id)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_6Atom.id) 2#64 rec opt
        (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
        hsp hsp224 hsret_bd hopt_none hpa_p1 hsa_p1 hpa_p2 hsa_p2
        hpl hcode hext (spkSavedRegs_step hs_f) hoff48 rfl rfl rfl rfl
    · unfold SpkSavedArea SpkFieldsStackOwn ptsToU64; sep_frame
  · have hwt_eq : wt = .varint := by cases wt <;> first | rfl | (simp [WireType.toNat] at hcbnz_wt)
    subst hwt_eq
    rcases spk_step1_budget hpa_cur hsa_cur hpa_rem hsa_rem with
      ⟨_, _, _, _, hpa72, hsa72, hpa_p1, hsa_p1, hpa_p2, hsa_p2, _, _, hnext_bud⟩
    have hsplit_bs := ptsTo_split_at_drop (dq := dqSlice) hslice_bd hrest_le hrest_drop
    rw [hsplit_bs]; sym_steps to 0x11c
    have hr64 : rest.length < 2 ^ 64 := by unfold FILE_CAP at hbs_cap; omega
    sym_call (cli_prost_decode_varint_atom_ok m (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
      (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest paCur saCur hr64 hpl hctx hext)
    have hs_dv := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›
    cases hdv : decodeVarint rest with
    | some p =>
      rcases p with ⟨val, nextBs⟩; dsimp only []
      sep_rw [Entails.of_eq hsplit_bs.symm]
      dsimp only [SignedPreKeyRecordStructure.mergeField, mergeUint32] at hopt_step
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, hdv, Option.map_some] at hopt_step
      obtain ⟨k, hkpos, hkle, hndrop⟩ := decodeVarintAux_suffix rest 0 0 val nextBs hdv
      have hn_lt_rest : nextBs.length < rest.length := by rw [hndrop, List.length_drop]; omega
      obtain ⟨hn_le_bs, hn_drop_bs⟩ := drop_chain hrest_le hrest_drop (suffix_of_drop_k hkle hndrop).1 (suffix_of_drop_k hkle hndrop).2
      sym_open_inv as ⟨hx0_0, hx1_val⟩
      rw [hx1_val, show bs.length - rest.length + (rest.length - nextBs.length) = bs.length - nextBs.length by omega]
      sym_branch htbz
      · sym_steps to 0x5c
        rcases hnext_bud _ (Nat.le_of_succ_le hopt_step.2) with ⟨hpa_n, hsa_n, hpa_rn, hsa_rn⟩
        apply reaches_perm_from_2nd
        · exact spk_after_field_at_5c m slicePtr dqSlice bs physOut slotsOut rb
            { rec with id := val.setWidth 32 } opt nextBs curLen paCur saCur
            hsp hsp224 hsret_bd hbs_cap (by omega) hn_le_bs hn_drop_bs hopt_step.1
            hpa_n hsa_n hpa_rn hsa_rn hcode ih (spkSavedRegs_step hs_dv)
        · unfold SpkSavedArea SpkFieldsStackOwn ptsToU32; sep_frame
      · exfalso; rw [hx0_0] at htbz; cases htbz
    | none =>
      sym_bind_regs rDv; dsimp only []; sep_rw [Entails.of_eq hsplit_bs.symm]
      dsimp only [SignedPreKeyRecordStructure.mergeField, mergeUint32] at hopt_step
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, hdv, Option.map_none] at hopt_step
      sym_open_inv as ⟨hx0_1⟩
      refine Reaches.mono_pre (by sep_rw [cliProstDecodeErr0Own_peek_nz m.Block rDv.x1]; exact Entails.rfl) ?_
      sym_open_inv as ⟨herr_nz⟩
      sym_branch htbz
      · exfalso; rw [hx0_1] at htbz; cases htbz
      · sym_branch hcbz_x1
        · exfalso; simp only [beq_iff_eq] at hcbz_x1; exact herr_nz hcbz_x1
        · split_seg (rb.sp - 224#64 + 112#64) [8, 40]
          forget_pts (rb.sp - 224#64 + 104#64) (leBytes64 (rb.sp - 224#64)) 8 (by simp [leBytes64])
          apply reaches_pull_ctx_regs ctx
          sym_steps to 0x288
          apply reaches_perm_from_2nd
          · exact spk_push_err_at_288 m slicePtr dqSlice bs physOut slotsOut rb rDv.x1
              (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_5Atom.id)
              (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_6Atom.id) 2#64 rec opt
              (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
              hsp hsp224 hsret_bd hopt_step hpa_p1 hsa_p1 hpa_p2 hsa_p2
              hpl hcode hext (spkSavedRegs_step hs_dv) hoff48 rfl rfl rfl rfl
          · unfold SpkSavedArea SpkFieldsStackOwn ptsToU64; sep_frame

set_option maxHeartbeats 400000 in
private theorem spk_branch_tag5_at_b0 (wt : WireType) (rec : SignedPreKeyRecordStructure)
    (opt : Option SignedPreKeyRecordStructure) (rest : List (BitVec 8))
    (curLen curSteps paCur saCur : Nat) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat) (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64)
    (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64) (hbs_cap : bs.length ≤ FILE_CAP)
    (hrest_lt : rest.length < curLen) (hrest_le : rest.length ≤ bs.length)
    (hrest_drop : rest = bs.drop (bs.length - rest.length))
    (hopt_step : match SignedPreKeyRecordStructure.mergeField rec 5 wt rest with
      | none => opt = none
      | some (rec', nextBs) =>
        opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs ∧
          spkDecodeSteps nextBs.length rec' nextBs + 1 ≤ curSteps)
    (hpa_cur : spkLoopPhys curSteps ≤ paCur) (hsa_cur : spkLoopSlots curSteps ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys curSteps) (hsa_rem : slotsOut ≤ saCur - spkLoopSlots curSteps)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl) (hext : CliParseExtDeps onExit pl ctx m)
    (ih : SpkLoopIH ctx m slicePtr dqSlice bs opt curLen physOut slotsOut rb)
    (hs : SpkSavedRegs rb r) (hx0_wt : r.x0 = BitVec.ofNat 64 wt.toNat) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0xb0#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗ SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
        ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗ ptsToUninit rb.x0 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  rcases spk_off_eq (rb.sp - 224#64) with ⟨hoff56, hoff48, hoff40, hoff39, _, _, _, _⟩
  dsimp only [SpkSavedArea, SpkFieldsStackOwn]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := BitVec.ofNat 64 wt.toNat, x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r hx0_wt; subst hsp_r hx29_r hx19_r hx24_r hx0_wt; rfl]
  sym_steps; sym_branch hbne_wt
  · have hwt_ne : wt ≠ .sixtyFourBit := by intro heq; subst heq; simp [WireType.toNat] at hbne_wt
    have hopt_none : opt = none := by
      dsimp only [SignedPreKeyRecordStructure.mergeField, mergeFixed64] at hopt_step; simp [hwt_ne] at hopt_step; exact hopt_step
    sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
    refine forget_cursor_and_slice (rb.sp - 224#64) _ _ (by sep_frame; exact Entails.rfl) ?_
    split_seg (rb.sp - 224#64 + 112#64) [8, 1, 1, 38]
    sym_steps to 0x260
    refine spk_reaches_materialize_any (rb.sp - 224#64 + 122#64) 38 (by sep_frame; exact Entails.rfl)
      fun pad38 hpad38 => ?_
    let bActual := (BitVec.ofNat 64 wt.toNat).truncate 8
    let kindBs := leBytes64 0x8000000000000006#64 ++ ([bActual] ++ ([1#8] ++ pad38))
    have hcomb := pack_kind_u64_u8_u8_tail (rb.sp - 224#64 + 112#64) 0x8000000000000006#64 bActual 1#8 pad38 hpad38
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcomb
    sep_rw [Entails.of_eq hcomb]
    rcases spk_step1_budget hpa_cur hsa_cur hpa_rem hsa_rem with ⟨hpa_2, hsa_2, hpa_r2, hsa_r2, _⟩
    apply reaches_pull_ctx_regs ctx; apply reaches_perm_from_2nd
    · exact spk_from_and_push_at_260 m slicePtr dqSlice bs physOut slotsOut rb kindBs rec opt paCur saCur
        hsp hsp224 hsret_bd hopt_none
        (prostKindNonOwning_of_word ([bActual] ++ ([1#8] ++ pad38)) (by simp [hpad38]) (k := 6) (by decide) rfl)
        hpa_2 hsa_2 hpa_r2 hsa_r2 hpl hcode hext (spkSavedRegs_step hs)
    · unfold SpkSavedArea SpkFieldsStackOwn; sep_frame
  · have hwt_eq : wt = .sixtyFourBit := by cases wt <;> first | rfl | (simp [WireType.toNat] at hbne_wt)
    subst hwt_eq
    rcases spk_step1_budget hpa_cur hsa_cur hpa_rem hsa_rem with
      ⟨hpa_2, hsa_2, hpa_r2, hsa_r2, _, _, _, _, _, _, _, _, hnext_bud⟩
    sym_open_inv [CliProstBufCursorOwn] as ⟨hbpp_bd, hsl_bd, hrest_bd⟩
    sym_steps; sym_branch hblo8
    · have hlt8 : rest.length < 8 := by
        have hlt_bv : BitVec.ofNat 64 rest.length < 8#64 := by simpa using hblo8
        rwa [BitVec.lt_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold FILE_CAP at hbs_cap; omega : rest.length < 2 ^ 64)] at hlt_bv
      have hopt_none : opt = none := by
        dsimp only [SignedPreKeyRecordStructure.mergeField, mergeFixed64] at hopt_step
        rcases rest with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩
        any_goals simpa using hopt_step
        simp at hlt8; omega
      refine forget_cursor_and_slice (rb.sp - 224#64) _ _ (by sep_frame; exact Entails.rfl) ?_
      split_seg (rb.sp - 224#64 + 112#64) [8, 40]
      sym_steps to 0x260
      refine spk_reaches_materialize_any (rb.sp - 224#64 + 120#64) 40 (by sep_frame; exact Entails.rfl)
        fun pad40 hpad40 => ?_
      have hcomb := pack_ptsTo_u64_tail (rb.sp - 224#64 + 112#64) 0x8000000000000007#64 pad40 (by simp [hpad40])
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcomb
      sep_rw [Entails.of_eq hcomb]
      apply reaches_pull_ctx_regs ctx; apply reaches_perm_from_2nd
      · exact spk_from_and_push_at_260 m slicePtr dqSlice bs physOut slotsOut rb
          (leBytes64 0x8000000000000007#64 ++ pad40) rec opt paCur saCur hsp hsp224 hsret_bd hopt_none
          (prostKindNonOwning_of_word pad40 hpad40 (k := 7) (by decide) rfl)
          hpa_2 hsa_2 hpa_r2 hsa_r2 hpl hcode hext (spkSavedRegs_step hs)
      · unfold SpkSavedArea SpkFieldsStackOwn; sep_frame
    · have hge8 : 8 ≤ rest.length := by
        have hnot : ¬ (BitVec.ofNat 64 rest.length < 8#64) := by simpa using hblo8
        rw [BitVec.lt_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold FILE_CAP at hbs_cap; omega : rest.length < 2 ^ 64)] at hnot
        change ¬ rest.length < 8 at hnot; omega
      rcases rest with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, nextBs⟩⟩⟩⟩⟩⟩⟩⟩
      any_goals (simp at hge8)
      dsimp only [SignedPreKeyRecordStructure.mergeField, mergeFixed64] at hopt_step
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Option.map_some] at hopt_step
      have hrl : (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length = nextBs.length + 8 := by simp
      have hsplit_bs : ptsTo slicePtr dqSlice bs =
          (ptsTo slicePtr dqSlice (bs.take (bs.length - (nextBs.length + 8))) ∗
           ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8))) dqSlice
             (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs)) := by
        have h := ptsTo_split_at_drop (dq := dqSlice) hslice_bd hrest_le hrest_drop; rwa [hrl] at h
      have hsplit_8 : ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8))) dqSlice
            (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs) =
          (ptsToU64 (slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8))) dqSlice
             (le64 b0 b1 b2 b3 b4 b5 b6 b7) ∗
           ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8) + 8)) dqSlice nextBs) := by
        have heq : b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs =
            leBytes64 (le64 b0 b1 b2 b3 b4 b5 b6 b7) ++ nextBs := by rw [leBytes64_le64]; rfl
        conv_lhs => rw [heq]
        have h := ptsTo_append (addr := slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8)))
          (dq := dqSlice) (bs1 := leBytes64 (le64 b0 b1 b2 b3 b4 b5 b6 b7)) (bs2 := nextBs)
          (by simp [leBytes64]; unfold FILE_CAP at hbs_cap; rw [hrl] at hrest_le; omega)
        rwa [show (leBytes64 (le64 b0 b1 b2 b3 b4 b5 b6 b7)).length = 8 by simp,
          show (slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8))) + 8#64 =
            slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8) + 8) by
              simp [BitVec.ofNat_add, BitVec.add_assoc]] at h
      rw [hrl, hsplit_bs, hsplit_8]; sym_steps to 0x5c
      sep_rw [Entails.of_eq hsplit_8.symm, Entails.of_eq hsplit_bs.symm]
      have hsuf8 : nextBs.length ≤ (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length ∧
          nextBs = (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).drop
            ((b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length - nextBs.length) :=
        ⟨by simp; omega, by rw [hrl, show nextBs.length + 8 - nextBs.length = 8 by omega]; rfl⟩
      obtain ⟨hn_le_bs, hn_drop_bs⟩ := drop_chain hrest_le hrest_drop hsuf8.1 hsuf8.2
      have hptr8 : slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8) + 8) =
          slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length) := by
        rw [hrl] at hrest_le; rw [show bs.length - (nextBs.length + 8) + 8 = bs.length - nextBs.length by omega]
      have hlen8 : BitVec.ofNat 64 (nextBs.length + 8) - 8#64 = BitVec.ofNat 64 nextBs.length :=
        bv64_ofNat_sub (by omega) (by unfold FILE_CAP at hbs_cap; rw [hrl] at hrest_le; omega)
      have hnew_bd : (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)).toNat + nextBs.length ≤ 2 ^ 64 := by
        have h := cursor_advance_bound hslice_bd (Nat.sub_le bs.length nextBs.length)
        rwa [Nat.sub_sub_self hn_le_bs] at h
      have hpack_cur :
          (ptsToU64 (rb.sp - 224#64 + 104#64) .full (rb.sp - 224#64) ∗
           ptsToU64 (rb.sp - 224#64) .full (slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8) + 8)) ∗
           ptsToU64 (rb.sp - 224#64 + 8#64) .full (BitVec.ofNat 64 (nextBs.length + 8) - 8#64)) ⊢
          CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
            (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs := by
        rw [hptr8, hlen8]; exact pure_sepConj_intro_left ⟨hbpp_bd, hsl_bd, hnew_bd⟩ (by sep_perm)
      rcases hnext_bud _ (Nat.le_of_succ_le hopt_step.2) with ⟨hpa_n, hsa_n, hpa_rn, hsa_rn⟩
      apply reaches_pull_ctx_regs ctx; apply reaches_perm_from_2nd
      · exact spk_after_field_at_5c m slicePtr dqSlice bs physOut slotsOut rb
          { rec with timestamp := le64 b0 b1 b2 b3 b4 b5 b6 b7 } opt nextBs curLen paCur saCur
          hsp hsp224 hsret_bd hbs_cap (by rw [hrl] at hrest_lt; omega) hn_le_bs hn_drop_bs hopt_step.1
          hpa_n hsa_n hpa_rn hsa_rn hcode ih (spkSavedRegs_step hs)
      · sep_rw [hpack_cur]; unfold SpkSavedArea SpkFieldsStackOwn ptsToU64; sep_frame

private theorem spk_branch_skip_at_12c (wt : WireType) (tag : Nat)
    (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (rest : List (BitVec 8)) (curLen curSteps paCur saCur : Nat) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat) (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64)
    (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64) (hbs_cap : bs.length ≤ FILE_CAP)
    (htag_lt : tag < 2 ^ 32) (hrest_lt : rest.length < curLen) (hrest_le : rest.length ≤ bs.length)
    (hrest_drop : rest = bs.drop (bs.length - rest.length))
    (hopt_step : match skipUnknown rec tag wt rest with
      | none => opt = none
      | some (rec', nextBs) =>
        opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs ∧
          spkDecodeSteps nextBs.length rec' nextBs + 1 ≤ curSteps)
    (hpa_cur : spkLoopPhys curSteps ≤ paCur) (hsa_cur : spkLoopSlots curSteps ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys curSteps) (hsa_rem : slotsOut ≤ saCur - spkLoopSlots curSteps)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl) (hext : CliParseExtDeps onExit pl ctx m)
    (ih : SpkLoopIH ctx m slicePtr dqSlice bs opt curLen physOut slotsOut rb)
    (hs : SpkSavedRegs rb r) (hx0_wt : r.x0.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hx1_tag : r.x1.truncate 32 = BitVec.ofNat 32 tag) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x12c#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗ SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
        ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗ ptsToUninit rb.x0 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hv134 := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x134
  have hsk_stack : 96 * (100 + 1) + 160 + m.mallocStackNeed ≤ spkDecodeSubStack m := (spkDecodeSubStack_bounds m).2.2.1
  have hoff56 := (spk_off_eq (rb.sp - 224#64)).1
  have hsplit_bs := ptsTo_split_at_drop (dq := dqSlice) hslice_bd hrest_le hrest_drop
  dsimp only [SpkSavedArea, SpkFieldsStackOwn]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64, x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r; subst hsp_r hx29_r hx19_r hx24_r; rfl]
  rw [hsplit_bs]
  rcases spk_step1_budget hpa_cur hsa_cur hpa_rem hsa_rem with
    ⟨_, _, _, _, hpa72, hsa72, _, _, _, _, hpa_e, hsa_e, hnext_bud⟩
  sym_steps to 0x134
  have hr64 : rest.length < 2 ^ 64 := by unfold FILE_CAP at hbs_cap; omega
  have htag_toNat : (BitVec.ofNat 32 tag).toNat = tag := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htag_lt]
  have h100_lt : 100 < 2 ^ 32 := by decide
  sym_call (cli_prost_skip_field_atom_ok m wt (BitVec.ofNat 32 tag) 100
    (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
    (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest paCur saCur hr64 hpl hctx hext)
  have hs_sk := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›
  sym_bind_regs rSk; rw [htag_toNat]
  cases hsk : skipField (2 * rest.length + 2) 100 tag wt rest with
  | some nextBs =>
    dsimp only []; sep_rw [Entails.of_eq hsplit_bs.symm]
    dsimp only [skipUnknown, recursionLimit] at hopt_step; rw [hsk] at hopt_step; dsimp only [Option.map] at hopt_step
    obtain ⟨hn_le_r, hn_drop_r⟩ := skipField_some_suffix _ _ _ _ _ _ hsk
    obtain ⟨hn_le_bs, hn_drop_bs⟩ := drop_chain hrest_le hrest_drop hn_le_r hn_drop_r
    sym_open_inv as ⟨hx0_0⟩
    rw [show bs.length - rest.length + (rest.length - nextBs.length) = bs.length - nextBs.length by omega]
    sym_branch hcbz
    · rcases hnext_bud _ (Nat.le_of_succ_le hopt_step.2) with ⟨hpa_n, hsa_n, hpa_rn, hsa_rn⟩
      apply reaches_perm_from_2nd
      · exact spk_after_field_at_5c m slicePtr dqSlice bs physOut slotsOut rb rec opt nextBs curLen paCur saCur
          hsp hsp224 hsret_bd hbs_cap (by omega) hn_le_bs hn_drop_bs hopt_step.1
          hpa_n hsa_n hpa_rn hsa_rn hcode ih (spkSavedRegs_step hs_sk)
      · unfold SpkSavedArea SpkFieldsStackOwn; sep_frame
    · exfalso; rw [hx0_0] at hcbz; simp at hcbz
  | none =>
    dsimp only []; sep_rw [Entails.of_eq hsplit_bs.symm]
    dsimp only [skipUnknown, recursionLimit] at hopt_step; rw [hsk] at hopt_step; dsimp only [Option.map] at hopt_step
    refine Reaches.mono_pre (by sep_rw [cliProstDecodeErr0Own_peek_nz m.Block rSk.x0]; exact Entails.rfl) ?_
    sym_open_inv as ⟨herr_nz⟩
    sym_branch hcbz
    · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
    · sym_steps to 0x290; sym_bind_regs rErr
      sep_rw [prostDecodeErrorBox4_of_err0 m.Block rSk.x0]
      forget_pts (rb.sp - 224#64 + 104#64) (leBytes64 (rb.sp - 224#64)) 8 (by simp [leBytes64])
      merge_seg (rb.sp - 224#64 + 104#64) [8, 48]
      rw [hopt_step]
      refine Reaches.mono_pre ?_
        (spk_epilogue_err_at_290 (r := rErr) m slicePtr dqSlice bs physOut slotsOut rb rSk.x0 rec
          (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) hsp hsp224 hsret_bd herr_nz
          hpa_e hsa_e hpl hcode hext (spkSavedRegs_step hs_sk) rfl)
      unfold SpkSavedArea SpkFieldsStackOwn; sep_frame

set_option maxHeartbeats 400000 in
set_option maxRecDepth 16384 in
private theorem spk_loop_body_at_68 (rec : SignedPreKeyRecordStructure)
    (opt : Option SignedPreKeyRecordStructure) (curBs : List (BitVec 8)) (paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64) (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP) (hcur_pos : 1 ≤ curBs.length) (hcur_le : curBs.length ≤ bs.length)
    (hcur_drop : curBs = bs.drop (bs.length - curBs.length))
    (hopt : opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField curBs.length rec curBs)
    (hpa_cur : spkLoopPhys (spkDecodeSteps curBs.length rec curBs) ≤ paCur)
    (hsa_cur : spkLoopSlots (spkDecodeSteps curBs.length rec curBs) ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys (spkDecodeSteps curBs.length rec curBs))
    (hsa_rem : slotsOut ≤ saCur - spkLoopSlots (spkDecodeSteps curBs.length rec curBs))
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl) (hext : CliParseExtDeps onExit pl ctx m)
    (ih : SpkLoopIH ctx m slicePtr dqSlice bs opt curBs.length physOut slotsOut rb)
    (hs : SpkSavedRegs rb r) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x68#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗ SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)) curBs ∗
        ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗ ptsToUninit rb.x0 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hv6c := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x6c
  have hdv_stack : 160 + m.mallocStackNeed ≤ spkDecodeSubStack m := by have h := (spkDecodeSubStack_bounds m).2.2.1; omega
  rcases spk_off_eq (rb.sp - 224#64) with ⟨hoff56, hoff48, hoff40, _, _, _, _, _⟩
  rcases spk_step1_budget hpa_cur hsa_cur hpa_rem hsa_rem with
    ⟨hpa_2, hsa_2, hpa_r2, hsa_r2, hpa72, hsa72, hpa_p1, hsa_p1, _, _, hpa_e, hsa_e, _⟩
  have hpa_from : IO_STEP_PHYS ≤ paCur := by omega
  have hsa_from : IO_STEP_SLOTS ≤ saCur := by omega
  have hpa_frem : physOut ≤ paCur - IO_STEP_PHYS := by omega
  have hsa_frem : slotsOut ≤ saCur - IO_STEP_SLOTS := by omega
  have hcur_ne : curBs ≠ [] := by intro h; rw [h] at hcur_pos; simp at hcur_pos
  have hsplit_bs := ptsTo_split_at_drop (dq := dqSlice) hslice_bd hcur_le hcur_drop
  dsimp only [SpkSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64, x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r; subst hsp_r hx29_r hx19_r hx24_r; rfl]
  rw [hsplit_bs]; sym_steps to 0x6c
  have hcur64 : curBs.length < 2 ^ 64 := by unfold FILE_CAP at hbs_cap; omega
  sym_call (cli_prost_decode_varint_atom_ok m (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
    (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)) dqSlice curBs paCur saCur hcur64 hpl hctx hext)
  have hs_dv := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›
  cases hdv : decodeVarint curBs with
  | none =>
    sym_bind_regs rDv; dsimp only []; sep_rw [Entails.of_eq hsplit_bs.symm]
    have hopt_none : opt = none := hopt.trans (spk_decodeLoop_step_key_none hcur_ne (by simp [decodeKey, hdv]))
    sym_open_inv as ⟨hx0_1⟩
    refine Reaches.mono_pre (by sep_rw [cliProstDecodeErr0Own_peek_nz m.Block rDv.x1]; exact Entails.rfl) ?_
    sym_open_inv as ⟨herr_nz⟩
    sym_branch htbz
    · sep_rw [prostDecodeErrorBox4_of_err0 m.Block rDv.x1]
      forget_pts (rb.sp - 224#64 + 104#64) (leBytes64 (rb.sp - 224#64)) 8 (by simp [leBytes64])
      merge_seg (rb.sp - 224#64 + 104#64) [8, 48]
      rw [hopt_none]
      refine Reaches.mono_pre ?_
        (spk_epilogue_err_at_290 (r := rDv) m slicePtr dqSlice bs physOut slotsOut rb rDv.x1 rec
          (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) hsp hsp224 hsret_bd herr_nz
          hpa_e hsa_e hpl hcode hext (spkSavedRegs_step hs_dv) rfl)
      unfold SpkSavedArea; sep_frame
    · exfalso; rw [hx0_1] at htbz; cases htbz
  | some p =>
    rcases p with ⟨key, rest⟩; dsimp only []; sep_rw [Entails.of_eq hsplit_bs.symm]
    obtain ⟨kd, hkd1, hkd_le, hrest_drop0⟩ := decodeVarintAux_suffix curBs 0 0 key rest hdv
    obtain ⟨hrest_le, hrest_drop⟩ := drop_chain hcur_le hcur_drop (suffix_of_drop_k hkd_le hrest_drop0).1 (suffix_of_drop_k hkd_le hrest_drop0).2
    have hrest_lt : rest.length < curBs.length := by rw [hrest_drop0, List.length_drop]; omega
    sym_open_inv as ⟨hx0_0, hx1_key⟩
    rw [hx1_key, show bs.length - curBs.length + (curBs.length - rest.length) = bs.length - rest.length by omega]
    sym_branch htbz
    · exfalso; rw [hx0_0] at htbz; cases htbz
    · sym_steps; sym_branch hkey_hi
      · have hge32 : 2 ^ 32 ≤ key.toNat := key_hi32_iff.mp hkey_hi
        have hopt_none : opt = none := hopt.trans (spk_decodeLoop_step_key_none hcur_ne (by simp only [decodeKey, hdv, hge32, ↓reduceIte]))
        sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
        refine forget_cursor_and_slice (rb.sp - 224#64) _ _ (by sep_frame; exact Entails.rfl) ?_
        split_seg (rb.sp - 224#64 + 112#64) [8, 8, 32]
        sym_steps to 0x174
        refine spk_reaches_materialize_any (rb.sp - 224#64 + 128#64) 32 (by sep_frame; exact Entails.rfl) fun pad32 hpad32 => ?_
        have hcomb := pack_ptsTo_u64_tail (rb.sp - 224#64 + 120#64) key pad32 (by simp [hpad32])
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcomb; sep_rw [Entails.of_eq hcomb]
        apply reaches_pull_ctx_regs ctx; apply reaches_perm_from_2nd
        · exact spk_from_err_at_174 m slicePtr dqSlice bs physOut slotsOut rb 0x8000000000000004#64 4
            (leBytes64 key ++ pad32) rec opt paCur saCur hsp hsp224 hsret_bd hopt_none
            (by decide) rfl (by simp [leBytes64, hpad32]) hpa_from hsa_from hpa_frem hsa_frem
            hpl hcode hext (spkSavedRegs_step hs_dv) rfl
        · unfold SpkSavedArea; sep_frame
      · have hlt32 : key.toNat < 2 ^ 32 := by
          by_contra hge; exact Bool.false_ne_true (hkey_hi.symm.trans (key_hi32_iff.mpr (by omega)))
        have hnot_ge32 : ¬ (2 ^ 32 ≤ key.toNat) := by omega
        sym_steps; sym_branch hwt_ge6
        · have hwt_none : WireType.ofNat? (key.toNat % 8) = none := by
            rw [← key_and7_toNat]; exact wireType_ofNat_of_ge6 (of_decide_eq_true hwt_ge6)
          have hopt_none : opt = none := hopt.trans (spk_decodeLoop_step_key_none hcur_ne (by simp only [decodeKey, hdv, hnot_ge32, ↓reduceIte, hwt_none]))
          sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
          refine forget_cursor_and_slice (rb.sp - 224#64) _ _ (by sep_frame; exact Entails.rfl) ?_
          split_seg (rb.sp - 224#64 + 112#64) [8, 8, 32]
          sym_steps to 0x174
          refine spk_reaches_materialize_any (rb.sp - 224#64 + 128#64) 32 (by sep_frame; exact Entails.rfl) fun pad32 hpad32 => ?_
          have hcomb := pack_ptsTo_u64_tail (rb.sp - 224#64 + 120#64) (key &&& 7#64) pad32 (by simp [hpad32])
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcomb; sep_rw [Entails.of_eq hcomb]
          apply reaches_pull_ctx_regs ctx; apply reaches_perm_from_2nd
          · exact spk_from_err_at_174 m slicePtr dqSlice bs physOut slotsOut rb 0x8000000000000003#64 3
              (leBytes64 (key &&& 7#64) ++ pad32) rec opt paCur saCur hsp hsp224 hsret_bd hopt_none
              (by decide) rfl (by simp [leBytes64, hpad32]) hpa_from hsa_from hpa_frem hsa_frem
              hpl hcode hext (spkSavedRegs_step hs_dv) rfl
          · unfold SpkSavedArea; sep_frame
        · have hlt6 : key &&& 0x7#64 < 6#64 := by
            by_contra hge; exact (of_decide_eq_false hwt_ge6) (BitVec.not_lt.mp hge)
          obtain ⟨wt, hwt_some0, hwt_val⟩ := wireType_ofNat_of_lt6 hlt6
          have hwt_some : WireType.ofNat? (key.toNat % 8) = some wt := by rwa [← key_and7_toNat]
          sym_steps; rw [ubfm3_lsr3_eq hlt32, hwt_val]
          sym_branch htag0
          · have htag_z : key.toNat / 8 = 0 := by
              have h := congrArg BitVec.toNat (beq_iff_eq.mp htag0)
              rwa [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : key.toNat / 8 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : key.toNat / 8 < 2 ^ 32)] at h
            have hdiv_lt1 : key.toNat / 8 < 1 := by omega
            have hopt_none : opt = none := hopt.trans (spk_decodeLoop_step_key_none hcur_ne (by simp only [decodeKey, hdv, hnot_ge32, ↓reduceIte, hwt_some, hdiv_lt1]))
            sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
            refine forget_cursor_and_slice (rb.sp - 224#64) _ _ (by sep_frame; exact Entails.rfl) ?_
            split_seg (rb.sp - 224#64 + 112#64) [8, 40]
            sym_steps to 0x174
            refine spk_reaches_materialize_any (rb.sp - 224#64 + 120#64) 40 (by sep_frame; exact Entails.rfl) fun pad40 hpad40 => ?_
            apply reaches_perm_from_2nd
            · exact spk_from_err_at_174 m slicePtr dqSlice bs physOut slotsOut rb 0x8000000000000005#64 5
                pad40 rec opt paCur saCur hsp hsp224 hsret_bd hopt_none (by decide) rfl hpad40
                hpa_from hsa_from hpa_frem hsa_frem hpl hcode hext (spkSavedRegs_step hs_dv) rfl
            · unfold SpkSavedArea; sep_frame
          · have htag_pos : 1 ≤ key.toNat / 8 := by
              by_contra h0
              have hz : key.toNat / 8 = 0 := by omega
              rw [hz] at htag0; simp at htag0
            have hdiv_ge1 : ¬ (key.toNat / 8 < 1) := by omega
            have htag_lt29 : key.toNat / 8 < 2 ^ 29 := by omega
            have hdk_ok : decodeKey curBs = some ((key.toNat / 8, wt), rest) := by
              simp only [decodeKey, hdv, hnot_ge32, ↓reduceIte, hwt_some, hdiv_ge1]
            generalize key.toNat / 8 = tag at htag_pos htag_lt29 hdk_ok ⊢
            have hsteps_pos : 1 ≤ spkDecodeSteps curBs.length rec curBs := spk_decodeSteps_pos rec hcur_ne
            have hopt_step : match SignedPreKeyRecordStructure.mergeField rec tag wt rest with
                | none => opt = none
                | some (rec', nextBs) =>
                  opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs ∧
                    spkDecodeSteps nextBs.length rec' nextBs + 1 ≤ spkDecodeSteps curBs.length rec curBs := by
              cases hm : SignedPreKeyRecordStructure.mergeField rec tag wt rest with
              | none => exact hopt.trans (spk_decodeLoop_step_merge_none hcur_ne hdk_ok hm)
              | some q =>
                refine ⟨hopt.trans (spk_decodeLoop_step_ok hcur_ne hdk_ok hm), ?_⟩
                have := spk_decodeSteps_step_ok hcur_ne hdk_ok hm; omega
            have hx0_wt8 : (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat := by cases wt <;> decide
            match tag with
            | 0 => omega
            | 1 =>
              sym_steps to 0x114
              apply reaches_perm_from_2nd
              · exact spk_branch_tag1_at_114 m slicePtr dqSlice bs physOut slotsOut rb wt rec opt rest
                  curBs.length (spkDecodeSteps curBs.length rec curBs) paCur saCur
                  hsp hsp224 hsret_bd hslice_bd hbs_cap hrest_lt hrest_le hrest_drop hopt_step
                  hpa_cur hsa_cur hpa_rem hsa_rem hpl hctx hext ih (spkSavedRegs_step hs_dv) rfl
              · unfold SpkSavedArea; sep_frame
            | 2 =>
              sym_steps to 0xec
              apply reaches_perm_from_2nd
              · exact spk_branch_bytes_tag_ok m slicePtr dqSlice bs physOut slotsOut rb .pubKey wt rec opt rest
                  curBs.length (spkDecodeSteps curBs.length rec curBs) paCur saCur
                  hsp hsp224 hsret_bd hslice_bd hbs_cap hsteps_pos hrest_lt hrest_le hrest_drop hopt_step
                  hpa_cur hsa_cur hpa_rem hsa_rem hpl hctx hext ih (spkSavedRegs_step hs_dv) hx0_wt8
              · unfold SpkSavedArea; sep_frame
            | 3 =>
              sym_steps to 0x4c
              apply reaches_perm_from_2nd
              · exact spk_branch_bytes_tag_ok m slicePtr dqSlice bs physOut slotsOut rb .privKey wt rec opt rest
                  curBs.length (spkDecodeSteps curBs.length rec curBs) paCur saCur
                  hsp hsp224 hsret_bd hslice_bd hbs_cap hsteps_pos hrest_lt hrest_le hrest_drop hopt_step
                  hpa_cur hsa_cur hpa_rem hsa_rem hpl hctx hext ih (spkSavedRegs_step hs_dv) hx0_wt8
              · unfold SpkSavedArea; sep_frame
            | 4 =>
              sym_steps to 0x100
              apply reaches_perm_from_2nd
              · exact spk_branch_bytes_tag_ok m slicePtr dqSlice bs physOut slotsOut rb .sig wt rec opt rest
                  curBs.length (spkDecodeSteps curBs.length rec curBs) paCur saCur
                  hsp hsp224 hsret_bd hslice_bd hbs_cap hsteps_pos hrest_lt hrest_le hrest_drop hopt_step
                  hpa_cur hsa_cur hpa_rem hsa_rem hpl hctx hext ih (spkSavedRegs_step hs_dv) hx0_wt8
              · unfold SpkSavedArea; sep_frame
            | 5 =>
              sym_steps to 0xb0
              apply reaches_perm_from_2nd
              · exact spk_branch_tag5_at_b0 m slicePtr dqSlice bs physOut slotsOut rb wt rec opt rest
                  curBs.length (spkDecodeSteps curBs.length rec curBs) paCur saCur
                  hsp hsp224 hsret_bd hslice_bd hbs_cap hrest_lt hrest_le hrest_drop hopt_step
                  hpa_cur hsa_cur hpa_rem hsa_rem hpl hctx hext ih (spkSavedRegs_step hs_dv) rfl
              · unfold SpkSavedArea; sep_frame
            | tag6 + 6 =>
              dsimp only [SignedPreKeyRecordStructure.mergeField] at hopt_step
              have htr32 : (BitVec.ofNat 64 (tag6 + 6)).truncate 32 = BitVec.ofNat 32 (tag6 + 6) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              obtain ⟨hc_le2, hc_eq3, hc_eq4, hc_ne5⟩ := spk_tag_gt5_conds (tag := tag6 + 6) (by omega) htag_lt29
              sym_steps; sym_branch hle2
              · exfalso; have hle_bv : ((BitVec.ofNat 64 (tag6 + 6)).truncate 32).sle 2#32 = true := by simpa [BitVec.sle] using hle2
                rw [htr32, hc_le2] at hle_bv; cases hle_bv
              · sym_steps; sym_branch heq3
                · exfalso; change (BitVec.truncate 32 (BitVec.ofNat 64 (tag6 + 6)) == 3#32) = true at heq3
                  rw [htr32, hc_eq3] at heq3; cases heq3
                · sym_steps; sym_branch heq4
                  · exfalso; change (BitVec.truncate 32 (BitVec.ofNat 64 (tag6 + 6)) == 4#32) = true at heq4
                    rw [htr32, hc_eq4] at heq4; cases heq4
                  · sym_steps; sym_branch hne5
                    · apply reaches_perm_from_2nd
                      · exact spk_branch_skip_at_12c m slicePtr dqSlice bs physOut slotsOut rb wt (tag6 + 6) rec opt rest
                          curBs.length (spkDecodeSteps curBs.length rec curBs) paCur saCur
                          hsp hsp224 hsret_bd hslice_bd hbs_cap (by omega) hrest_lt hrest_le hrest_drop hopt_step
                          hpa_cur hsa_cur hpa_rem hsa_rem hpl hctx hext ih (spkSavedRegs_step hs_dv) hx0_wt8
                          (by dsimp only; rw [htr32]; apply BitVec.eq_of_toNat_eq; simp)
                      · unfold SpkSavedArea; sep_frame
                    · exfalso; change (BitVec.truncate 32 (BitVec.ofNat 64 (tag6 + 6)) != 5#32) = false at hne5
                      rw [htr32, hc_ne5] at hne5; cases hne5

private theorem spk_loop_at_68 (opt : Option SignedPreKeyRecordStructure)
    (hsp : rb.sp.toNat % 16 = 0) (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64) (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP) (hpl : CliParsePlacement pl)
    (hctx : ctx ⊢ CliParseLoadedCtx pl) (hext : CliParseExtDeps onExit pl ctx m) :
    ∀ (n : Nat) (curBs : List (BitVec 8)) (rec : SignedPreKeyRecordStructure) (paCur saCur : Nat),
      curBs.length = n → 1 ≤ curBs.length → curBs.length ≤ bs.length →
      curBs = bs.drop (bs.length - curBs.length) →
      opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField curBs.length rec curBs →
      spkLoopPhys (spkDecodeSteps curBs.length rec curBs) ≤ paCur →
      spkLoopSlots (spkDecodeSteps curBs.length rec curBs) ≤ saCur →
      physOut ≤ paCur - spkLoopPhys (spkDecodeSteps curBs.length rec curBs) →
      slotsOut ≤ saCur - spkLoopSlots (spkDecodeSteps curBs.length rec curBs) →
      ∀ (r : MachineRegs), SpkSavedRegs rb r →
        Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x68#64)
          (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗ SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
            CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
              (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)) curBs ∗
            ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗ ptsToUninit rb.x0 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
          (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro curBs rec paCur saCur hn hpos hle hdrop hopt hpa hsa hpr hsr r hs; subst hn
    exact spk_loop_body_at_68 m slicePtr dqSlice bs physOut slotsOut rb rec opt curBs paCur saCur
      hsp hsp224 hsret_bd hslice_bd hbs_cap hpos hle hdrop hopt hpa hsa hpr hsr hpl hctx hext
      (fun nextBs rec' paNext saNext hlt => ih nextBs.length hlt nextBs rec' paNext saNext rfl) hs

end SpkDecodeImpl

/-! ## 4. Public Entrypoints: `signed_pre_key_decode_atom_ok` & `decode_kyber_pre_key_*` -/

private theorem stackBelow_dup_bound (sp : BitVec 64) (cap : Nat) :
    StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
  unfold StackBelow
  exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 16384 in
/-- `0-sorry` contract for `<SignedPreKeyRecordStructure as prost::Message>::decode`. -/
theorem signed_pre_key_decode_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id) ctx
      (signedPreKeyDecodeSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hv6c := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x6c
  have hdv_stack : 160 + m.mallocStackNeed ≤ spkDecodeSubStack m := by have h := (spkDecodeSubStack_bounds m).2.2.1; omega
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [signedPreKeyDecodeSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hsret_bd, hslice_bd, hbs_cap, hpa, hsa⟩
  subst hx0
  refine Reaches.mono_pre (by sep_rw [stackBelow_dup_bound rb.sp (224 + spkDecodeSubStack m)]; exact Entails.rfl) ?_
  sym_open_inv as ⟨hsp224⟩
  have hsp224_le : 224 ≤ 224 + spkDecodeSubStack m := by omega
  sym_stack_alloc 224
  apply reaches_pull_ctx_regs ctx
  have hsp0_224 := spk_sub224_bound hsp224
  have hoff56 := (spk_off_eq (rb.sp - 224#64)).1
  split_seg (rb.sp - 224#64) [16, 16, 16, 16, 16, 16, 4, 4, 8, 48, 16, 16, 16, 16]
  sym_steps to 0x68
  rw [hx1, hx2]; sym_bind_regs rInit
  have hs_init : SpkSavedRegs rb rInit := ⟨rfl, rfl, rfl, rfl, {}⟩
  have hp0 := ptsToU64_pair_eq (rb.sp - 224#64) slicePtr (BitVec.ofNat 64 bs.length)
  have hp16 := ptsToU64_pair_eq (rb.sp - 224#64 + 16#64) 0#64 1#64
  have hp32 := ptsToU64_pair_eq (rb.sp - 224#64 + 32#64) 0#64 0#64
  have hp48 := ptsToU64_pair_eq (rb.sp - 224#64 + 48#64) 1#64 0#64
  have hp64 := ptsToU64_pair_eq (rb.sp - 224#64 + 64#64) 0#64 1#64
  have hp80 := ptsToU64_pair_eq (rb.sp - 224#64 + 80#64) 0#64 0#64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp16 hp32 hp48 hp64 hp80
  sep_rw [Entails.of_eq hp0, Entails.of_eq hp16, Entails.of_eq hp32, Entails.of_eq hp48, Entails.of_eq hp64, Entails.of_eq hp80]
  have hv1 := rustVecU8Own_nil m.Block (rb.sp - 224#64 + 16#64) (by bv_omega)
  have hv2 := rustVecU8Own_nil m.Block (rb.sp - 224#64 + 40#64) (by bv_omega)
  have hv3 := rustVecU8Own_nil m.Block (rb.sp - 224#64 + 64#64) (by bv_omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv1 hv2 hv3
  sep_rw [hv1, hv2, hv3]
  have hcur_init :
      (ptsTo (rb.sp - 224#64 + 104#64) .full (leBytes64 (rb.sp - 224#64)) ∗
       ptsToU64 (rb.sp - 224#64) .full slicePtr ∗ ptsToU64 (rb.sp - 224#64 + 8#64) .full (BitVec.ofNat 64 bs.length)) ⊢
      CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64) slicePtr bs :=
    pure_sepConj_intro_left ⟨by bv_omega, by omega, hslice_bd⟩ Entails.rfl
  change Reaches _ _ _ (SpkDecodePost m rb.x0 slicePtr dqSlice bs
    (if bs.isEmpty then none else SignedPreKeyRecordStructure.decode bs)
    (physAvail - spkLoopPhys (spkDecodeSteps bs.length .empty bs))
    (slotsAvail - spkLoopSlots (spkDecodeSteps bs.length .empty bs)) rb)
  cases bs with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, List.length_nil, spkDecodeSteps] at hcur_init hslice_bd hpa hsa ⊢
    sep_rw [hcur_init]; apply reaches_pull_ctx_regs ctx
    rcases spk_step1_budget hpa hsa (Nat.le_refl _) (Nat.le_refl _) with ⟨_, _, _, _, hpa72, hsa72, _, _, _, _, hpa_e, hsa_e, _⟩
    sym_steps to 0x6c
    sym_call (cli_prost_decode_varint_atom_ok m (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
      slicePtr dqSlice [] physAvail slotsAvail (by decide) hpl hctx hext)
    have hs_dv := spkSavedRegs_after_call hs_init ‹CalleeSavedPreserved _ _›
    rw [show decodeVarint [] = none from rfl]; dsimp only []
    sym_bind_regs rDv; sym_open_inv as ⟨hx0_1⟩
    refine Reaches.mono_pre (by sep_rw [cliProstDecodeErr0Own_peek_nz m.Block rDv.x1]; exact Entails.rfl) ?_
    sym_open_inv as ⟨herr_nz⟩
    sym_branch htbz
    · sep_rw [prostDecodeErrorBox4_of_err0 m.Block rDv.x1]
      forget_pts (rb.sp - 224#64 + 104#64) (leBytes64 (rb.sp - 224#64)) 8 (by simp [leBytes64])
      merge_seg (rb.sp - 224#64 + 104#64) [8, 48]
      refine Reaches.mono_pre ?_
        (spk_epilogue_err_at_290 (r := rDv) m slicePtr dqSlice [] (physAvail - spkLoopPhys 0) (slotsAvail - spkLoopSlots 0)
          rb rDv.x1 SignedPreKeyRecordStructure.empty (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)
          hsp hsp224 hsret_bd herr_nz hpa_e hsa_e hpl hcode hext (spkSavedRegs_step hs_dv) rfl)
      unfold SpkSavedArea SpkFieldsStackOwn SignedPreKeyRecordStructure.empty ptsToU32 ptsToU64; sep_frame
    · exfalso; rw [hx0_1] at htbz; cases htbz
  | cons b0 bs0 =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    refine Reaches.mono_pre ?_
      (spk_loop_at_68 m slicePtr dqSlice (b0 :: bs0)
        (physAvail - spkLoopPhys (spkDecodeSteps (b0 :: bs0).length .empty (b0 :: bs0)))
        (slotsAvail - spkLoopSlots (spkDecodeSteps (b0 :: bs0).length .empty (b0 :: bs0)))
        rb (SignedPreKeyRecordStructure.decode (b0 :: bs0))
        hsp hsp224 hsret_bd hslice_bd hbs_cap hpl hctx hext
        (b0 :: bs0).length (b0 :: bs0) SignedPreKeyRecordStructure.empty physAvail slotsAvail
        rfl (by simp) (Nat.le_refl _) (by simp) rfl hpa hsa (Nat.le_refl _) (Nat.le_refl _) rInit hs_init)
    simp only [Nat.sub_self, BitVec.add_zero]; sep_rw [hcur_init]
    unfold SpkSavedArea SpkFieldsStackOwn SignedPreKeyRecordStructure.empty ptsToU32 ptsToU64; sep_frame

set_option maxHeartbeats 400000 in
set_option maxRecDepth 16384 in
theorem decode_kyber_pre_key_full_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliDecodeKyberPreKeyAtom.id) ctx
      (decodeKyberPreKeyFullSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDecodeKyberPreKeyAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hv18 := hpl.no_veneers cliDecodeKyberPreKeyAtom.id 0x18
  have hv64 := hpl.no_veneers cliDecodeKyberPreKeyAtom.id 0x64
  have hsub_stack := (spkDecodeSubStack_bounds m).2.2.2.2.2.2
  have hfree_le : 32 + m.freeStackNeed ≤ 224 + spkDecodeSubStack m := by
    have hf := (spkDecodeSubStack_bounds m).2.2.2.2.2.1; omega
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [decodeKyberPreKeyFullSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hsret_bd, hslice_bd, hbs_cap, hbs_steps, hpa, hsa⟩
  subst hx0
  obtain ⟨hpa_loop, hsa_loop⟩ := spkLoop_le_decodeSpk hbs_steps
  have hpa_spk : spkLoopPhys (spkDecodeSteps bs.length .empty bs) ≤ physAvail := Nat.le_trans hpa_loop hpa
  have hsa_spk : spkLoopSlots (spkDecodeSteps bs.length .empty bs) ≤ slotsAvail := Nat.le_trans hsa_loop hsa
  sym_stack_alloc 128
  apply reaches_pull_ctx_regs ctx
  have hsp8_bd : (rb.sp - 128#64 + 8#64).toNat + 88 ≤ 2 ^ 64 := by bv_omega
  split_seg (rb.sp - 128#64) [8, 88, 16, 16]
  sym_steps to 0x18; rw [hx1, hx2]
  sym_call (signed_pre_key_decode_atom_ok m (rb.sp - 128#64 + 8#64) slicePtr dqSlice bs physAvail slotsAvail hpl hctx hext)
  have hcs_dec : CalleeSavedPreserved _ _ := ‹_›
  sep_rw [m.Heap_mono
    (show physAvail - DECODE_SPK_PHYS ≤ physAvail - spkLoopPhys (spkDecodeSteps bs.length .empty bs) by omega)
    (show slotsAvail - DECODE_SPK_SLOTS ≤ slotsAvail - spkLoopSlots (spkDecodeSteps bs.length .empty bs) by omega)]
  let sp0 := rb.sp - 128#64
  cases hopt : (if bs.isEmpty then none else SignedPreKeyRecordStructure.decode bs) with
  | some rec =>
    have kres_eq : (if bs.isEmpty then .error .invalidProtobufEncoding else KyberPreKeyRecord.deserialize bs) = .ok ⟨rec⟩ := by
      cases hb : bs.isEmpty
      · simp [hb, KyberPreKeyRecord.deserialize] at hopt ⊢; simp [hopt]
      · simp [hb] at hopt
    rw [kres_eq]; dsimp only [SignedPreKeyDecodeResultOwn, SignedPreKeyRecordStructureOwn]
    sym_open_inv as ⟨pad4, _, hpad4⟩
    refine spk_reaches_open_vec m.Block (sp0 + 8#64) _ (by sep_frame; exact Entails.rfl)
      fun cap1 ptr1 _ hle1 hc1_63 hp1_ne hbd1 => ?_
    refine spk_reaches_open_vec m.Block ((sp0 + 8#64) + 24#64) _ (by sep_frame; exact Entails.rfl)
      fun cap2 ptr2 _ hle2 hc2_63 hp2_ne hbd2 => ?_
    refine spk_reaches_open_vec m.Block ((sp0 + 8#64) + 48#64) _ (by sep_frame; exact Entails.rfl)
      fun cap3 ptr3 _ hle3 hc3_63 hp3_ne hbd3 => ?_
    let wIdPad : BitVec 64 := word64OfBytesLE (leBytes32 rec.id ++ pad4) 0
    have hwIdPad : leBytes64 wIdPad = leBytes32 rec.id ++ pad4 := by
      have hl8 : (leBytes32 rec.id ++ pad4).length = 8 := by simp [hpad4]
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
      exact List.take_of_length_le (Nat.le_of_eq hl8)
    have hp88 : (ptsToU32 (sp0 + 88#64) .full rec.id ∗ ptsTo (sp0 + 92#64) .full pad4) = ptsToU64 (sp0 + 88#64) .full wIdPad := by
      have h := ptsTo_append (addr := sp0 + 88#64) (dq := .full) (bs1 := leBytes32 rec.id) (bs2 := pad4) (by simp [hpad4])
      rw [show (leBytes32 rec.id).length = 4 by simp, show (sp0 + 88#64) + 4#64 = sp0 + 92#64 by bv_omega, ← hwIdPad] at h
      exact h.symm
    have hp24 := (ptsToU64_pair_eq (sp0 + 24#64) (BitVec.ofNat 64 rec.publicKey.length) (BitVec.ofNat 64 cap2)).symm
    have hp40 := (ptsToU64_pair_eq (sp0 + 40#64) ptr2 (BitVec.ofNat 64 rec.privateKey.length)).symm
    have hp64 := (ptsToU64_pair_eq (sp0 + 64#64) ptr3 (BitVec.ofNat 64 rec.signature.length)).symm
    have hp80 := (ptsToU64_pair_eq (sp0 + 80#64) rec.timestamp wIdPad).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp24 hp40 hp64 hp80
    refine Reaches.mono_pre (by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [Entails.of_eq hp88, Entails.of_eq hp24, Entails.of_eq hp40, Entails.of_eq hp64, Entails.of_eq hp80]
      exact Entails.rfl) ?_
    dsimp only [sp0]; apply reaches_pull_ctx_regs ctx
    sym_steps; sym_branch hcmn
    · exfalso; have heq : BitVec.ofNat 64 cap1 + 1#64 = 0#64 := beq_iff_eq.mp hcmn; bv_omega
    · sym_steps
      forget_pts (sp0 + 8#64) (leBytes64 (BitVec.ofNat 64 cap1)) 8 (by simp [leBytes64])
      forget_pts (sp0 + 16#64) (leBytes64 ptr1) 8 (by simp [leBytes64])
      forget_pts (sp0 + 24#64) (leBytes64 (BitVec.ofNat 64 rec.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 cap2)) 16 (by simp [leBytes64])
      forget_pts (sp0 + 40#64) (leBytes64 ptr2 ++ leBytes64 (BitVec.ofNat 64 rec.privateKey.length)) 16 (by simp [leBytes64])
      forget_pts (sp0 + 56#64) (leBytes64 (BitVec.ofNat 64 cap3)) 8 (by simp [leBytes64])
      forget_pts (sp0 + 64#64) (leBytes64 ptr3 ++ leBytes64 (BitVec.ofNat 64 rec.signature.length)) 16 (by simp [leBytes64])
      forget_pts (sp0 + 80#64) (leBytes64 rec.timestamp ++ leBytes64 wIdPad) 16 (by simp [leBytes64])
      merge_seg sp0 [8, 8, 8, 16, 16, 8, 16, 16]
      dsimp only [sp0]; apply reaches_pull_ctx_regs ctx
      sym_stack_free; sym_bind_regs rEnd
      have hcs_end : CalleeSavedPreserved rb rEnd :=
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
          x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcs_dec.d8_eq, d9_eq := hcs_dec.d9_eq, d10_eq := hcs_dec.d10_eq, d11_eq := hcs_dec.d11_eq,
          d12_eq := hcs_dec.d12_eq, d13_eq := hcs_dec.d13_eq, d14_eq := hcs_dec.d14_eq, d15_eq := hcs_dec.d15_eq }
      refine AtomSep.Reaches.ret rfl hcs_end (Entails.trans ?_ (AtomSep.bupd_intro _))
      rw [AtomSep.Pure.leBytes128_append (BitVec.ofNat 64 cap2) (BitVec.ofNat 64 rec.publicKey.length),
          AtomSep.Pure.leBytes128_append (BitVec.ofNat 64 rec.privateKey.length) ptr2,
          AtomSep.Pure.leBytes128_append (BitVec.ofNat 64 rec.signature.length) ptr3]
      have h16_32 : ptsTo (rb.x0 + 16#64) .full
          ((leBytes64 (BitVec.ofNat 64 rec.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 cap2)) ++
           (leBytes64 ptr2 ++ leBytes64 (BitVec.ofNat 64 rec.privateKey.length))) =
          (ptsTo (rb.x0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 rec.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 cap2)) ∗
           ptsTo (rb.x0 + 32#64) .full (leBytes64 ptr2 ++ leBytes64 (BitVec.ofNat 64 rec.privateKey.length))) := by
        have h := ptsTo_append (addr := rb.x0 + 16#64) (dq := .full)
          (bs1 := leBytes64 (BitVec.ofNat 64 rec.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 cap2))
          (bs2 := leBytes64 ptr2 ++ leBytes64 (BitVec.ofNat 64 rec.privateKey.length)) (by simp [leBytes64])
        rwa [show (leBytes64 (BitVec.ofNat 64 rec.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 cap2)).length = 16 by simp [leBytes64],
          show (rb.x0 + 16#64) + 16#64 = rb.x0 + 32#64 by bv_omega] at h
      have hq72 : leBytes128 (word128OfBytesLE
          (leBytes64 ptr3 ++ (leBytes64 (BitVec.ofNat 64 rec.signature.length) ++
            (leBytes64 rec.timestamp ++ leBytes64 wIdPad))) 16) =
          leBytes64 rec.timestamp ++ leBytes64 wIdPad := by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [leBytes64])]; simp [leBytes64]
      have hs48 : ptsTo (rb.x0 + 48#64) .full (leBytes64 (BitVec.ofNat 64 cap3)) = ptsToU64 (rb.x0 + 48#64) .full (BitVec.ofNat 64 cap3) := rfl
      have hs0 := ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 cap1) ptr1
      have hs16 := ptsToU64_pair_eq (rb.x0 + 16#64) (BitVec.ofNat 64 rec.publicKey.length) (BitVec.ofNat 64 cap2)
      have hs32 := ptsToU64_pair_eq (rb.x0 + 32#64) ptr2 (BitVec.ofNat 64 rec.privateKey.length)
      have hs56 := ptsToU64_pair_eq (rb.x0 + 56#64) ptr3 (BitVec.ofNat 64 rec.signature.length)
      have hs72 := ptsToU64_pair_eq (rb.x0 + 72#64) rec.timestamp wIdPad
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs16 hs32 hs56 hs72
      have hs80 : ptsToU64 (rb.x0 + 80#64) .full wIdPad =
          (ptsToU32 (rb.x0 + 80#64) .full rec.id ∗ ptsTo (rb.x0 + 84#64) .full pad4) := by
        unfold ptsToU64; rw [hwIdPad]
        have h := ptsTo_append (addr := rb.x0 + 80#64) (dq := .full) (bs1 := leBytes32 rec.id) (bs2 := pad4) (by simp [hpad4])
        rwa [show (leBytes32 rec.id).length = 4 by simp, show (rb.x0 + 80#64) + 4#64 = rb.x0 + 84#64 by bv_omega] at h
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [h16_32, hq72, hs48, hs0, hs16, hs32, hs56, hs72, hs80]
      have hv1 := pack_rustVecU8 m.Block rb.x0 ptr1 cap1 rec.publicKey (by omega) hle1 hc1_63 hp1_ne hbd1
      have hv2 := pack_rustVecU8 m.Block (rb.x0 + 24#64) ptr2 cap2 rec.privateKey (by bv_omega) hle2 hc2_63 hp2_ne hbd2
      have hv3 := pack_rustVecU8 m.Block (rb.x0 + 48#64) ptr3 cap3 rec.signature (by bv_omega) hle3 hc3_63 hp3_ne hbd3
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv2 hv3
      have hrec_pack :
          (RustVecU8Own m.Block rb.x0 .full rec.publicKey ∗
           RustVecU8Own m.Block (rb.x0 + 24#64) .full rec.privateKey ∗
           RustVecU8Own m.Block (rb.x0 + 48#64) .full rec.signature ∗
           ptsToU64 (rb.x0 + 72#64) .full rec.timestamp ∗ ptsToU32 (rb.x0 + 80#64) .full rec.id ∗
           ptsTo (rb.x0 + 84#64) .full pad4) ⊢ KyberPreKeyResultOwn m.Block rb.x0 .full (.ok ⟨rec⟩) := by
        unfold KyberPreKeyResultOwn SignedPreKeyRecordStructureOwn
        refine Entails.trans ?_ (sepExists_intro _ pad4)
        exact pure_sepConj_intro_left ⟨hsret_bd, hpad4⟩ Entails.rfl
      sep_rw [hv1, hv2, hv3, hrec_pack]; sep_frame
  | none =>
    have kres_eq : (if bs.isEmpty then .error .invalidProtobufEncoding else KyberPreKeyRecord.deserialize bs) =
        .error .invalidProtobufEncoding := by
      cases hb : bs.isEmpty
      · simp [hb, KyberPreKeyRecord.deserialize] at hopt ⊢; simp [hopt]
      · rfl
    rw [kres_eq]; dsimp only [SignedPreKeyDecodeResultOwn]
    sym_open_inv as ⟨errPtr, tail72, _, htail72⟩
    refine Reaches.mono_pre (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl) ?_
    apply reaches_pull_ctx_regs ctx
    sym_steps to 0x64
    sym_call (cli_drop_glue_decode_error_in_parse_ctx m errPtr 4
      (physAvail - DECODE_SPK_PHYS) (slotsAvail - DECODE_SPK_SLOTS) hpl hctx hext.runtimeCtx hext.mallocCtx)
    have hcs_drop : CalleeSavedPreserved _ _ := ‹_›
    split_seg rb.x0 [16, 40, 32]
    sym_steps
    refine spk_reaches_materialize_any (rb.x0 + 16#64) 40 (by sep_frame; exact Entails.rfl) fun pad40 hpad40 => ?_
    refine spk_reaches_materialize_any (rb.x0 + 56#64) 32 (by sep_frame; exact Entails.rfl) fun tail32 htail32 => ?_
    forget_pts (sp0 + 8#64) (leBytes64 vecNoneNicheWord) 8 (by simp [leBytes64])
    forget_pts (sp0 + 16#64) (leBytes64 errPtr) 8 (by simp [leBytes64])
    forget_pts (sp0 + 24#64) tail72 72 htail72
    merge_seg sp0 [8, 8, 8, 72]
    dsimp only [sp0]; apply reaches_pull_ctx_regs ctx
    sym_stack_free; sym_bind_regs rEnd
    have hcs_end : CalleeSavedPreserved rb rEnd :=
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
        x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs_drop.d8_eq.trans hcs_dec.d8_eq, d9_eq := hcs_drop.d9_eq.trans hcs_dec.d9_eq,
        d10_eq := hcs_drop.d10_eq.trans hcs_dec.d10_eq, d11_eq := hcs_drop.d11_eq.trans hcs_dec.d11_eq,
        d12_eq := hcs_drop.d12_eq.trans hcs_dec.d12_eq, d13_eq := hcs_drop.d13_eq.trans hcs_dec.d13_eq,
        d14_eq := hcs_drop.d14_eq.trans hcs_dec.d14_eq, d15_eq := hcs_drop.d15_eq.trans hcs_dec.d15_eq }
    refine AtomSep.Reaches.ret rfl hcs_end (Entails.trans ?_ (AtomSep.bupd_intro _))
    rw [ptsToU64_pair_eq rb.x0 vecNoneNicheWord 0x8000000000000002#64]
    have hspe : (ptsToU64 (rb.x0 + 8#64) .full 0x8000000000000002#64 ∗ ptsTo (rb.x0 + 16#64) .full pad40) ⊢
        SignalProtocolErrorOwn m.Block (rb.x0 + 8#64) .full .invalidProtobufEncoding := by
      unfold SignalProtocolErrorOwn
      refine Entails.trans ?_ (sepExists_intro _ (.copy 2 pad40))
      refine pure_sepConj_intro_left (by intro pl40 h; cases h) ?_
      unfold SignalProtocolErrorValOwn
      rw [show (rb.x0 + 8#64) + 8#64 = rb.x0 + 16#64 by bv_omega]
      exact pure_sepConj_intro_left ⟨by bv_omega, by decide, hpad40⟩ Entails.rfl
    have herr_pack :
        (ptsToU64 rb.x0 .full vecNoneNicheWord ∗
         SignalProtocolErrorOwn m.Block (rb.x0 + 8#64) .full .invalidProtobufEncoding ∗
         ptsTo (rb.x0 + 56#64) .full tail32) ⊢
        KyberPreKeyResultOwn m.Block rb.x0 .full (.error .invalidProtobufEncoding) := by
      unfold KyberPreKeyResultOwn
      refine Entails.trans ?_ (sepExists_intro _ tail32)
      exact pure_sepConj_intro_left ⟨hsret_bd, htail32⟩ Entails.rfl
    sep_rw [hspe, herr_pack]; sep_frame

/-- Non-empty slice specialization of `decode_kyber_pre_key_full_atom_ok`, matching
`StoresDefs.decodeKyberPreKeySpec` directly (`1 ≤ bs.length`, as guaranteed at all `stores::record()`
callsites). -/
theorem decode_kyber_pre_key_nonempty_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hne : bs ≠ [])
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliDecodeKyberPreKeyAtom.id) ctx
      (decodeKyberPreKeySpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) := by
  rw [← decodeKyberPreKeyFullSpec_eq_of_nonempty m sretPtr slicePtr dqSlice bs physAvail slotsAvail hne]
  exact decode_kyber_pre_key_full_atom_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail hpl hctx hext

end LibsignalBinary.Proofs.Cli.ParseProstDecode
