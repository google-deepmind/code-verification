/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey6 -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5PreKeyDeserDecomp
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Common.FastSep

/-!
# Unified `P043` `PreKeyRecord::deserialize` ProofLib V5 Proof & `MallocngIface` Contracts (`Protocol.CodecsPreKey`)

Proves the unified allocator-parametric `P043` entry point (`pre_key_record_deserialize_gen_atom_ok`)
via `ProtoV5PreKeyDeserDecomp` (ProofLib V5 Tier 0 `MidProg`) and instantiates it for `MallocngIface`
(`pre_key_record_deserialize_atom_ok`, `pre_key_record_deserialize_sym_ok`,
`pre_key_record_deserialize_sym_32k_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPreKey

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  CodeAtomLoaded RODataAtomLoaded
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_intro roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Pure (leBytes32_length leBytes64_length leBytes128_length)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (SignalProtocolError)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey skipField mergeBytes mergeUint32)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open CryptoVerification.RecordCodecs (
  PreKeyRecord PreKeyRecordStructure decodeFieldsLoop skipUnknown
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx decodeVarintSlowSym decodeErrorPushSym decodeErrorFromKindSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own PreKeyRecordOwn
  SignalProtocolErrorValOwn SignalProtocolErrorOwn speTagBaseWord
  ProstKindNonOwning ProstStackEntry ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire ProtocolExtSpqr SliceRefOwn DecodeVarintSlowPost decodeVarintSlowCallSpec
  prostDecodeErrorFromCallSpec prostDecodeErrorPushCallSpec invalidVarintKindWord
  prostPushCapAfter prostPushPhysAfter prostPushSlotsAfter
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec dropGlueDecodeErrorAtom dropGlueDecodeErrorBoxSpec
  drop_glue_decode_error_box_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProtocolProstPrimitives ProstBufCursorOwn ProstDecodeErr0Own prostDecodeErr0Own_peek_nz
  mergeVarintField decodeVarintSliceAtom prostInt32MergeAtom prostBytesMergeVecAtom
  prostSkipFieldAtom decodeVarintSliceSpec prostInt32MergeSpec prostBytesMergeVecSpec
  prostSkipFieldSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (
  preKeyRecordDeserializeSym FILE_CAP DECODE_SPK_PHYS DECODE_SPK_SLOTS
  PreKeyRecordResultOwn preKeyRecordDeserializeSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey2 (
  prostDecodeSubStack prostDecodeSubStack_bounds
  prostLoopPhys prostLoopSlots prostLoop_le_budget
  prostBytesMergeStepPhys_le prostCost72_bounds prostPush0_facts
  prostKindNonOwning_of_word prostDecodeErrInner_to_box4 prostDecodeErr0Own_to_box4
  bv64_ofNat_sub cursor_advance_bound cursor_chain_ptr
  ptsToU64_pair_eq ptsTo_split_at_drop ptsTo_split_last_at_m1
  signExtend64_bit63 signExtend32_ze64_bit31 decodeVarint_cons_bit7_false
  decodeVarintAux_suffix varintSlow_some_iff decodeVarint_none_of_varintSlow_none
  drop_chain suffix_of_drop_k skipField_some_suffix mergeBytes_some_suffix
  mergeUint32_some_suffix mergeVarintField_eq_mergeUint32
  wireType_ofNat_of_lt6 wireType_ofNat_of_ge6 key_and7_toNat key_hi32_iff
  lsr_w_3_toNat pkr_mergeField_some_suffix decodeLoop_step_key_none decodeLoop_step_key_some
  lsr32_bne_zero_iff bv32_eq_ofNat_iff trunc32_ze64 ubfm64_lsr32_eq ubfm32_lsr3_eq
  decodeKey_of_ge32 decodeKey_of_wt_none decodeKey_of_tag0 decodeKey_of_valid
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey3 (preKeyRecordDeserializeAtom)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey6 (
  pkrResOfLoop PkrLoopBackend
  pkrBytesMergeSpec pkrInt32MergeSpec pkrSkipFieldSpec
  pkrDecodeVarintSliceSpec pkrDecodeVarintSlowSpec
)
open LibsignalBinary.Generated.Protocol (
  cst16_off3e0Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_126Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_128Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_82Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_127Atom
)
open GeneratedLean.VDec.ProtoV5PreKeyDeserDecomp (
  protoPreKeyDeser_cc protoPreKeyDeser_ccTable protoPreKeyDeser_hints
  protoPreKeyDeser_l1 protoPreKeyDeser_l2
  protoPreKeyDeser_atom_ok protoPreKeyDeser_no_tpidr
)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open scoped LibsignalBinary.Proofs.Common.FastSep

attribute [local irreducible] prostDecodeSubStack PreKeyRecordResultOwn

/-! ## 1. ProofLib V5 Helpers for `PreKeyRecord::deserialize` -/

private abbrev gprRegs (xs : List (BitVec 64)) : AtomSep.MachineRegs :=
  { x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64, x2 := xs.getD 2 0#64,
    x3 := xs.getD 3 0#64, x4 := xs.getD 4 0#64 }

private abbrev abiToV4Gpr (ccId nArgs nRets : Nat) (spec : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs nRets
    (fun xs => spec.pre (gprRegs xs))
    (fun xs rs => spec.post (gprRegs xs) (gprRegs rs))

private theorem unpack_rustVecU8 {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {bs : List (BitVec 8)} {R Q : SepProp}
    (h : ∀ cap buf, (p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64) →
      (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
       ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
       (if cap = 0 then emp else ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) ∗ R) ⊢ Q) :
    (RustVecU8Own block p .full bs ∗ R) ⊢ Q := by
  dsimp only [RustVecU8Own]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun buf => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hP => ?_
  exact Entails.trans (by simp only [↓reduceIte]; sep_perm) (h cap buf hP)

private theorem unpack_err0 {block : BitVec 64 → Nat → SepProp} {errBox : BitVec 64} {R Q : SepProp}
    (h : ∀ kindBytes, ProstKindNonOwning kindBytes →
      (ProstDecodeErrorInnerOwn block errBox kindBytes 0 [] ∗ R) ⊢ Q) :
    (ProstDecodeErr0Own block errBox ∗ R) ⊢ Q := by
  dsimp only [ProstDecodeErr0Own]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun kb => ?_
  rw [sepConj_assoc]; exact pure_sepConj_elim_left (h kb)

private theorem bupd_step {P P' Q : SepProp} [hE : AtomSep.IPM.ElimBupd Q]
    (hUpd : P ⊢ |==> P') (hNext : P' ⊢ Q) : P ⊢ Q :=
  Entails.trans (Entails.trans hUpd (AtomSep.bupd_mono hNext)) hE.elim_bupd

private theorem bupd_rw_sep {A B R Q : SepProp} [AtomSep.IPM.ElimBupd Q]
    (hUpd : A ⊢ |==> B) (hNext : B ∗ R ⊢ Q) : A ∗ R ⊢ Q :=
  bupd_step (ProofLib.Arm64.V5.bupd_sep_pair hUpd (bupd_intro R)) hNext

private theorem bupd_rew1 {A B R P : SepProp} (h1 : A ⊢ |==> B) (hNext : B ∗ R ⊢ P) : A ∗ R ⊢ |==> P :=
  Entails.trans (ProofLib.Arm64.V5.bupd_sep_pair h1 (bupd_intro R)) (AtomSep.bupd_mono hNext)

private theorem bupd_rew2 {A1 B1 A2 B2 R P : SepProp} (h1 : A1 ⊢ |==> B1) (h2 : A2 ⊢ |==> B2)
    (hNext : B1 ∗ B2 ∗ R ⊢ P) : A1 ∗ A2 ∗ R ⊢ |==> P :=
  Entails.trans (ProofLib.Arm64.V5.bupd_sep_pair h1 (ProofLib.Arm64.V5.bupd_sep_pair h2 (bupd_intro R))) (AtomSep.bupd_mono hNext)

private local instance instElimUninitArm64ProgWpOpsPure (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (pop : CorePureOp) (argVars : List VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    [hRest : AtomSep.IPM.ElimUninit
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit rest
        (evalCorePureOp (arm64V4Arch.symAddr ext) ab (arm64V4Arch.tlsBase cfg) pop (envGetList env argVars) :: env) k)] :
    AtomSep.IPM.ElimUninit
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit (.pure pop argVars :: rest) env k) :=
  @instElimUninitWpOpsPure SepProp (progArch arm64V4Arch .erased P ext cfg onExit) ext cfg ab onExit pop argVars rest env k hRest

private local instance instElimUninitArm64ProgWpOpsLoad (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (w : MemW) (addrVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimUninit
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit (.load w addrVar :: rest) env k) :=
  @instElimUninitWpOpsLoad SepProp (progArch arm64V4Arch .erased P ext cfg onExit) ext cfg ab onExit w addrVar rest env k

private local instance instElimUninitArm64ProgWpOpsCall (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (argVars : List VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimUninit
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit (.call sym cc argVars :: rest) env k) :=
  @instElimUninitWpOpsProgCall SepProp arm64V4Arch P ext cfg ab onExit sym cc argVars rest env k _

private local instance instElimBupdArm64ProgWpOpsStore (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit (.store w addrVar valVar :: rest) env k) :=
  @instElimBupdWpOpsStore SepProp (progArch arm64V4Arch .erased P ext cfg onExit) ext cfg ab onExit w addrVar valVar rest env k

private theorem pkr_to_blk {P' : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {blkId tgt : BlockId} {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {argVars : List VarId} {env : List Val} {P : SepProp}
    (h : P ⊢ jump tgt (envGetList env argVars)) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P' ext cfg onExit) .erased ext cfg ab onExit [] env
      (fun env' => wpTerm (progArch arm64V4Arch .erased P' ext cfg onExit) .erased ext blkId jump post tailPost (.br tgt argVars) env') := by
  dsimp only [wpOps]
  exact ProofLib.V4.Tactics.wpTerm_br_erased (A := progArch arm64V4Arch .erased P' ext cfg onExit) h

private theorem sp0_off_bd {sp0 : BitVec 64} {off sz : Nat}
    (h : sp0.toNat + 208 ≤ 2 ^ 64) (hle : off + sz ≤ 208) :
    (sp0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  by_cases hsz : sz = 0
  · subst hsz; exact Nat.le_of_lt (sp0 + BitVec.ofNat 64 off).isLt
  · have h1 : off < 2 ^ 64 := by omega
    have h2 : sp0.toNat + off < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega

private theorem dealloc_no_refund_in_runtime_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) :=
  AbiCallOk.conseq (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl)
    (fun _ _ => m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _))
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)

private theorem cst16_off3e0_bytes_eq :
    cst16_off3e0Atom.bytes = leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 2#64) := by decide +kernel

private theorem le128_roundtrip {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega),
    List.drop_zero, List.take_of_length_le (by omega)]

private theorem encodeLE_decodeLE_16 {bs : List (BitVec 8)} (h : bs.length = 16) :
    Val.encodeLE .w128 (Val.decodeLE .w128 bs) = bs := by
  dsimp only [Val.encodeLE, Val.decodeLE]
  exact le128_roundtrip h

private theorem ofNat64_eq_zero_iff {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by
  simp only [beq_iff_eq]; constructor
  · intro heq; have ht := congrArg BitVec.toNat heq; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at ht
  · intro h0; subst h0; rfl

private theorem uninit_split (base : BitVec 64) (a b total : Nat) (hab : a + b ≤ total)
    (hb : base.toNat + total ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 a) (total - a) =
      (ptsToUninit (base + BitVec.ofNat 64 a) b ∗ ptsToUninit (base + BitVec.ofNat 64 (a + b)) (total - (a + b))) := by
  have h1 := ptsToUninit_add (addr := base + BitVec.ofNat 64 a) (m := b) (n := total - (a + b)) (by omega)
  rw [show b + (total - (a + b)) = total - a by omega] at h1
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h1

private theorem bupd_u {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (hlen : bs.length = n) :
    ptsTo a .full bs ⊢ |==> ptsToUninit a n := by subst hlen; exact ptsTo_uninit_of_full a bs
private theorem bupd_u64 (a v : BitVec 64) : ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 := bupd_u (by simp)
private theorem bupd_u32 (a : BitVec 64) (v : BitVec 32) : ptsToU32 a .full v ⊢ |==> ptsToUninit a 4 := bupd_u (by simp)
private theorem bupd_join_u {A B : SepProp} {a a' : BitVec 64} {m n : Nat}
    (h1 : A ⊢ |==> ptsToUninit a m) (h2 : B ⊢ |==> ptsToUninit a' n)
    (h : m + n ≤ 2 ^ 64 := by omega) (ha : a' = a + BitVec.ofNat 64 m := by bv_omega) :
    (A ∗ B) ⊢ |==> ptsToUninit a (m + n) := by
  subst ha; exact Entails.trans (ProofLib.Arm64.V5.bupd_sep_pair h1 h2) (AtomSep.bupd_mono (Entails.of_eq (ptsToUninit_add h).symm))

private theorem vec_buf_to_uninit (block : BitVec 64 → Nat → SepProp) (buf : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8)) (hle : bs.length ≤ cap) (h63 : cap < 2 ^ 63) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) ⊢
      |==> (ptsToUninit buf cap ∗ block buf cap) := by
  refine Entails.trans (by sep_perm) (Entails.trans (ProofLib.Arm64.V5.bupd_sep_pair
    (bupd_join_u (bupd_u (a := buf) (bs := bs) rfl) (bupd_intro (ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length))) (by omega) rfl)
    (bupd_intro _)) ?_)
  rw [show bs.length + (cap - bs.length) = cap by omega]; exact Entails.rfl

private theorem pkr_cur_pack (sp0 curPtr : BitVec 64) (curBs : List (BitVec 8))
    (hc104 : (sp0 + 104#64).toNat + 8 ≤ 2 ^ 64) (hc32 : (sp0 + 32#64).toNat + 16 ≤ 2 ^ 64)
    (hcData : curPtr.toNat + curBs.length ≤ 2 ^ 64) :
    (ptsToU64 (sp0 + 104#64) .full (sp0 + 32#64) ∗
     ptsToU64 (sp0 + 32#64) .full curPtr ∗
     ptsToU64 (sp0 + 40#64) .full (BitVec.ofNat 64 curBs.length)) ⊢
      ProstBufCursorOwn (sp0 + 104#64) (sp0 + 32#64) curPtr curBs := by
  unfold ProstBufCursorOwn
  rw [show (sp0 + 32#64) + 8#64 = sp0 + 40#64 by bv_omega]
  exact pure_sepConj_intro_left ⟨hc104, hc32, hcData⟩ Entails.rfl

private theorem pkr_u64_split32 (p : BitVec 64) (v : BitVec 64) (lo : BitVec 32)
    (hb : leBytes64 v = leBytes32 lo ++ leBytes32 0#32) :
    ptsToU64 p .full v = (ptsToU32 p .full lo ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  change ptsTo p .full (leBytes64 v) = _; rw [hb, ptsTo_append (by simp)]; rfl

private theorem ptsTo_w128_pair (p : BitVec 64) (w : BitVec 128) (a b : BitVec 64)
    (hb : leBytes128 w = leBytes64 a ++ leBytes64 b) :
    ptsTo p .full (Val.encodeLE MemW.w128 (Val.v128 w)) = (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  rw [← ptsToU64_pair_eq p a b]; change ptsTo p .full (leBytes128 w) = _; rw [hb]

private theorem pkr_pack_88_16 (sp0 : BitVec 64) (len : BitVec 64) (id : BitVec 32)
    (pad4 : List (BitVec 8)) (hpad4 : pad4.length = 4) :
    (ptsToU64 (sp0 + 88#64) .full len ∗ ptsToU32 (sp0 + 96#64) .full id ∗ ptsTo (sp0 + 100#64) .full pad4) ⊢
      ptsTo (sp0 + 88#64) .full (leBytes64 len ++ leBytes32 id ++ pad4) := by
  rw [ptsTo_append (by simp [hpad4]), ptsTo_append (by simp)]
  simp only [List.length_append, leBytes64_length, leBytes32_length, BitVec.add_assoc, BitVec.reduceAdd]
  sep_perm

private theorem pack_ok_sret (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (hsret : sretPtr.toNat + 56 ≤ 2 ^ 64)
    (pubCap privCap : Nat) (pubBuf privBuf : BitVec 64) (st : PreKeyRecordStructure)
    (pad4 : List (BitVec 8)) (hpad4 : pad4.length = 4)
    (hpub : st.publicKey.length ≤ pubCap ∧ pubCap < 2 ^ 63 ∧ pubBuf ≠ 0#64 ∧ pubBuf.toNat + pubCap ≤ 2 ^ 64)
    (hpriv : st.privateKey.length ≤ privCap ∧ privCap < 2 ^ 63 ∧ privBuf ≠ 0#64 ∧ privBuf.toNat + privCap ≤ 2 ^ 64) :
    (ptsToU64 sretPtr .full (BitVec.ofNat 64 pubCap) ∗ ptsToU64 (sretPtr + 8#64) .full pubBuf ∗
     ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 st.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 privCap)) ∗
     ptsToU64 (sretPtr + 32#64) .full privBuf ∗
     ptsTo (sretPtr + 40#64) .full (leBytes64 (BitVec.ofNat 64 st.privateKey.length) ++ leBytes32 st.id ++ pad4) ∗
     (if pubCap = 0 then emp else ptsTo pubBuf .full st.publicKey ∗ ptsToUninit (pubBuf + BitVec.ofNat 64 st.publicKey.length) (pubCap - st.publicKey.length) ∗ block pubBuf pubCap) ∗
     (if privCap = 0 then emp else ptsTo privBuf .full st.privateKey ∗ ptsToUninit (privBuf + BitVec.ofNat 64 st.privateKey.length) (privCap - st.privateKey.length) ∗ block privBuf privCap)) ⊢
      PreKeyRecordResultOwn block sretPtr (.ok ⟨st⟩) := by
  have hp16 := ptsToU64_pair_eq (sretPtr + 16#64) (BitVec.ofNat 64 st.publicKey.length) (BitVec.ofNat 64 privCap)
  have hp40a := ptsTo_append (addr := sretPtr + 40#64) (dq := .full)
    (bs1 := leBytes64 (BitVec.ofNat 64 st.privateKey.length)) (bs2 := leBytes32 st.id ++ pad4) (by simp [hpad4])
  have hp40b := ptsTo_append (addr := sretPtr + 40#64 + 8#64) (dq := .full)
    (bs1 := leBytes32 st.id) (bs2 := pad4) (by simp [hpad4])
  simp only [AtomSep.length_leBytes64, AtomSep.length_leBytes32, BitVec.add_assoc, BitVec.reduceAdd] at hp16 hp40a hp40b
  rw [hp16, List.append_assoc, hp40a, hp40b]
  have hp24 : (sretPtr + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  unfold PreKeyRecordResultOwn PreKeyRecordOwn
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine pure_sepConj_intro_left ⟨hsret, hpad4⟩ ?_
  dsimp only [RustVecU8Own]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pubCap))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pubBuf))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ privCap)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ privBuf)))
  refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left ⟨by omega, hpub⟩ Entails.rfl)
    (sepConj_mono (pure_sepConj_intro_left ⟨hp24, hpriv⟩ Entails.rfl) Entails.rfl))
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64, ptsToU32]; sep_perm

private theorem pack_err_sret (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (hsret : sretPtr.toNat + 56 ≤ 2 ^ 64) (mid24 sc16 : List (BitVec 8))
    (hmid24 : mid24.length = 24) (hsc16 : sc16.length = 16) :
    (ptsTo sretPtr .full (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 2#64)) ∗
     ptsTo (sretPtr + 16#64) .full mid24 ∗ ptsTo (sretPtr + 40#64) .full sc16) ⊢
      PreKeyRecordResultOwn block sretPtr (.error .invalidProtobufEncoding) := by
  rw [ptsToU64_pair_eq sretPtr vecNoneNicheWord (speTagBaseWord + 2#64)]
  have h40 : (ptsTo (sretPtr + 16#64) .full mid24 ∗ ptsTo (sretPtr + 40#64) .full sc16) =
      ptsTo ((sretPtr + 8#64) + 8#64) .full (mid24 ++ sc16) := by
    have h := ptsTo_append (addr := sretPtr + 16#64) (dq := .full) (bs1 := mid24) (bs2 := sc16) (by simp [hmid24, hsc16])
    rw [hmid24, show (sretPtr + 16#64 : BitVec 64) + 24#64 = sretPtr + 40#64 by bv_omega] at h
    rw [show (sretPtr + 8#64 : BitVec 64) + 8#64 = sretPtr + 16#64 by bv_omega]; exact h.symm
  rw [sepConj_assoc, h40]; unfold PreKeyRecordResultOwn SignalProtocolErrorOwn
  refine pure_sepConj_intro_left hsret (sepConj_mono_right _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ (.copy 2 (mid24 ++ sc16)))
  refine pure_sepConj_intro_left (fun _ h => by cases h) ?_
  unfold SignalProtocolErrorValOwn
  exact pure_sepConj_intro_left ⟨by rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega, by decide +kernel, by simp [hmid24, hsc16]⟩ Entails.rfl

/-! ## 2. ProofLib V5 External Environment, Linking, & Unified Entry Proof -/

private theorem ab0_bound_208 {mcs : Nat} {ab : AllocaId → BitVec 64}
    (hMax : 208 + mcs ≤ 0xfffffffffffffff0)
    (hLay : FrameChunksAbLayoutMin (208 + mcs) 208 protoPreKeyDeser_hints.chunks ab) :
    (ab 0).toNat + 208 ≤ 2 ^ 64 := by
  obtain ⟨sp0, _, hMin, rfl⟩ := hLay
  have hGe : 208 + mcs ≤ sp0.toNat := hMin hMax
  change (sp0 + BitVec.ofInt 64 (-208)).toNat + 208 ≤ 2 ^ 64
  have hsp : sp0.toNat < 2 ^ 64 := sp0.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  change (sp0.toNat + (2 ^ 64 - 208)) % 2 ^ 64 + 208 ≤ 2 ^ 64
  omega

private def pkrSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0  => pl.atomAddr CodecsProstSpecs.prostBytesMergeVecAtom.id
  | 1  => pl.atomAddr CodecsProstSpecs.decodeVarintSliceAtom.id
  | 2  => pl.atomAddr CodecsProstSpecs.prostInt32MergeAtom.id
  | 3  => pl.atomAddr CodecsProstSpecs.prostSkipFieldAtom.id
  | 4  => pl.symAddr decodeVarintSlowSym
  | 5  => pl.symAddr decodeErrorFromKindSym
  | 6  => pl.symAddr rustDeallocSym
  | 7  => pl.atomAddr dropGlueDecodeErrorAtom.id
  | 8  => pl.atomAddr cst16_off3e0Atom.id
  | 9  => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_126Atom.id
  | 10 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_128Atom.id
  | 11 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_82Atom.id
  | 12 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_127Atom.id
  | 13 => pl.symAddr decodeErrorPushSym
  | 14 => pl.symAddr "_RNvCs4UbzI4zCyis_5bytes13panic_advance"
  | 15 => pl.atomAddr preKeyRecordDeserializeAtom.id
  | _  => 0#64

private def pkrStackOf (mcs : Nat) : SymId → Nat
  | 15 => 208 + mcs
  | _  => mcs

section PkrV5Env

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
  {m : MallocngIface onExit pl} {dqSlice : Dfrac} {physMin slotsMin stackNeed : Nat}

private structure PkrBytesMergeArg (B : PkrLoopBackend ctx m dqSlice physMin slotsMin stackNeed) where
  isField2 : Bool
  st : B.State
  curLen : Nat
  wt : WireType
  vecPtr : BitVec 64
  bufPP : BitVec 64
  slPtr : BitVec 64
  restPtr : BitVec 64
  oldBs : List (BitVec 8)
  rest : List (BitVec 8)
  hrest_lt : rest.length + 1 ≤ curLen
  hrest_cap : rest.length ≤ FILE_CAP
  hinv : B.Inv st curLen

private structure PkrVarintSliceArg (B : PkrLoopBackend ctx m dqSlice physMin slotsMin stackNeed) where
  st : B.State
  curLen : Nat
  srPtr : BitVec 64
  curPtr : BitVec 64
  curBs : List (BitVec 8)
  hpos : 1 ≤ curBs.length
  hlen : curBs.length = curLen
  hcap : curBs.length ≤ FILE_CAP
  hcond : ∃ hne : curBs ≠ [], 11 ≤ curBs.length ∨ (curBs.getLast hne).getLsbD 7 = false
  hinv : B.Inv st curLen

private structure PkrInt32MergeArg (B : PkrLoopBackend ctx m dqSlice physMin slotsMin stackNeed) where
  st : B.State
  curLen : Nat
  wt : WireType
  valPtr : BitVec 64
  bufPP : BitVec 64
  slPtr : BitVec 64
  restPtr : BitVec 64
  oldVal : BitVec 32
  rest : List (BitVec 8)
  hrest_lt : rest.length + 1 ≤ curLen
  hrest_cap : rest.length ≤ FILE_CAP
  hinv : B.Inv st curLen

private structure PkrSkipFieldArg (B : PkrLoopBackend ctx m dqSlice physMin slotsMin stackNeed) where
  st : B.State
  curLen : Nat
  wt : WireType
  tag32 : BitVec 32
  bufPP : BitVec 64
  slPtr : BitVec 64
  restPtr : BitVec 64
  rest : List (BitVec 8)
  hrest_lt : rest.length + 1 ≤ curLen
  hrest_cap : rest.length ≤ FILE_CAP
  hinv : B.Inv st curLen

private structure PkrVarintSlowArg (B : PkrLoopBackend ctx m dqSlice physMin slotsMin stackNeed) where
  st : B.State
  curLen : Nat
  outerPtr : BitVec 64
  slPtr : BitVec 64
  curPtr : BitVec 64
  curBs : List (BitVec 8)
  hpos : 1 ≤ curBs.length
  hlen : curBs.length = curLen
  hcap : curBs.length ≤ FILE_CAP
  hinv : B.Inv st curLen

private def pkrBytesMergeAbi (B : PkrLoopBackend ctx m dqSlice physMin slotsMin stackNeed)
    (a : PkrBytesMergeArg B) : AbiSpec :=
  match a.isField2 with
  | true => pkrBytesMergeSpec m.Heap m.Block B.Field2Own B.Field1Own B.Heap B.Inv (stackNeed - 208)
      physMin slotsMin a.wt a.vecPtr a.bufPP a.slPtr a.restPtr dqSlice a.oldBs a.rest a.st
  | false => pkrBytesMergeSpec m.Heap m.Block B.Field1Own B.Field2Own B.Heap B.Inv (stackNeed - 208)
      physMin slotsMin a.wt a.vecPtr a.bufPP a.slPtr a.restPtr dqSlice a.oldBs a.rest a.st

private def pkrExt (B : PkrLoopBackend ctx m dqSlice physMin slotsMin stackNeed) : Arm64EnvCtx :=
  let mcs := stackNeed - 208
  (Arm64EnvCtx.empty (pkrSymAddr pl) protoPreKeyDeser_ccTable)
    |>.withCallFam 0 1 (fun a : PkrBytesMergeArg B => abiToV4Gpr 1 3 1 (pkrBytesMergeAbi B a))
    |>.withCallFam 1 2 (fun a : PkrVarintSliceArg B =>
        abiToV4Gpr 2 3 0 (pkrDecodeVarintSliceSpec m.Heap m.Block B.Heap mcs physMin slotsMin a.srPtr a.curPtr dqSlice a.curBs a.st))
    |>.withCallFam 2 1 (fun a : PkrInt32MergeArg B =>
        abiToV4Gpr 1 3 1 (pkrInt32MergeSpec m.Heap m.Block B.Heap mcs physMin slotsMin a.wt a.valPtr a.bufPP a.slPtr a.restPtr dqSlice a.oldVal a.rest a.st))
    |>.withCallFam 3 3 (fun a : PkrSkipFieldArg B =>
        abiToV4Gpr 3 4 1 (pkrSkipFieldSpec m.Heap m.Block B.Heap mcs physMin slotsMin a.wt a.tag32 a.bufPP a.slPtr a.restPtr dqSlice a.rest a.st))
    |>.withCallFam 4 4 (fun a : PkrVarintSlowArg B =>
        abiToV4Gpr 4 1 2 (pkrDecodeVarintSlowSpec m.Heap m.Block B.Heap mcs physMin slotsMin a.outerPtr a.slPtr a.curPtr dqSlice a.curBs a.st))
    |>.withCallFam 5 5 (fun a : BitVec 64 × List (BitVec 8) × Nat × Nat =>
        abiToV4Gpr 5 1 1 (prostDecodeErrorFromCallSpec m.Heap m.Block a.1 .full a.2.1 a.2.2.1 a.2.2.2 (32 + m.mallocStackNeed)))
    |>.withCallFam 6 2 (fun a : BitVec 64 × Nat × Nat × Nat =>
        abiToV4Gpr 2 3 0 (freeBlockNoRefundSpec m.Heap m.Block a.1 a.2.1 a.2.2.1 a.2.2.2 m.freeStackNeed))
    |>.withCallFam 7 6 (fun a : BitVec 64 × Nat × Nat =>
        abiToV4Gpr 6 1 0 (dropGlueDecodeErrorBoxSpec m.Heap m.Block a.1 4 a.2.1 a.2.2 m.freeStackNeed))
    |>.withCallFam 13 7 (fun a : BitVec 64 × BitVec 64 × List (BitVec 8) × ProstStackEntry × Nat × Nat =>
        abiToV4Gpr 7 5 0 (prostDecodeErrorPushCallSpec m.Heap m.Block a.1 .full a.2.1 a.2.2.1 0 [] a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
          (176 + Nat.max m.mallocStackNeed m.reallocStackNeed)))

private theorem arm64ExtSound_withCallFam_abi
    {α : Type _} {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId}
    {nArgs nRets : Nat} (abiSpec : α → AbiSpec)
    (hPrev : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hStack : ∀ x, (abiSpec x).stackNeed ≤ stackOf sym)
    (hPre : ∀ x (rb : AtomSep.MachineRegs), (abiSpec x).pre (gprRegs (aapcs64GprVals nArgs rb)) ⊢ (abiSpec x).pre rb)
    (hPost : ∀ x (rb rb' : AtomSep.MachineRegs),
      (abiSpec x).post rb rb' ⊢ (abiSpec x).post (gprRegs (aapcs64GprVals nArgs rb)) (gprRegs (aapcs64GprVals nRets rb')))
    (hOk : ∀ x, AbiCallOk onExit (ext.symAddr sym) ctx (abiSpec x) .sysv)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx (ext.withCallFam sym ccId (fun x => abiToV4Gpr ccId nArgs nRets (abiSpec x))) stackOf .sysv :=
  arm64ExtSound_withCallFam_abiCallOk_gpr (abiSpec := abiSpec) hPrev hCc hStack hPre hPost hOk hA hR

private theorem pkrExtSound (B : PkrLoopBackend ctx m dqSlice physMin slotsMin stackNeed)
    (hst : 208 + prostDecodeSubStack m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hwire : ProtocolExtWire onExit pl ctx m) :
    Arm64ExtSound onExit ctx (pkrExt B) (pkrStackOf (stackNeed - 208)) .sysv := by
  have hsubB := prostDecodeSubStack_bounds m; unfold pkrExt
  refine arm64ExtSound_withCallFam_abi _ ?_ (by simp; rfl) (fun _ => by simp only [prostDecodeErrorPushCallSpec, pkrStackOf]; omega)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun a => hwire.prost_err_push_ok a.1 .full a.2.1 a.2.2.1 0 [] a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2)
  refine arm64ExtSound_withCallFam_abi _ ?_ (by simp; rfl) (fun _ => by simp only [dropGlueDecodeErrorBoxSpec, pkrStackOf]; omega)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun a => drop_glue_decode_error_box_atom_ok m a.1 4 a.2.1 a.2.2 hpl halloc hrt hm)
  refine arm64ExtSound_withCallFam_abi _ ?_ (by simp; rfl) (fun _ => by simp only [freeBlockNoRefundSpec, pkrStackOf]; omega)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun a => dealloc_no_refund_in_runtime_ctx m a.1 a.2.1 a.2.2.1 a.2.2.2 hpl hrt hm)
  refine arm64ExtSound_withCallFam_abi _ ?_ (by simp; rfl) (fun _ => by simp only [prostDecodeErrorFromCallSpec, pkrStackOf]; omega)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun a => hwire.prost_err_from_ok a.1 .full a.2.1 a.2.2.1 a.2.2.2)
  refine arm64ExtSound_withCallFam_abi _ ?_ (by simp; rfl) (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl)
    (fun a _ _ => by dsimp only [pkrDecodeVarintSlowSpec, gprRegs, aapcs64GprVals]; cases varintSlow a.curBs <;> exact Entails.rfl)
    (fun a => by simpa [Arm64EnvCtx.empty, pkrSymAddr] using B.decode_varint_slow a.st a.curLen a.outerPtr a.slPtr a.curPtr a.curBs a.hpos a.hlen a.hcap a.hinv)
  refine arm64ExtSound_withCallFam_abi _ ?_ (by simp; rfl) (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl)
    (fun a _ _ => by dsimp only [pkrSkipFieldSpec, gprRegs, aapcs64GprVals]; cases skipField (2 * a.rest.length + 2) 100 a.tag32.toNat a.wt a.rest <;> exact Entails.rfl)
    (fun a => by simpa [Arm64EnvCtx.empty, pkrSymAddr] using B.skip_field a.st a.curLen a.wt a.tag32 a.bufPP a.slPtr a.restPtr a.rest a.hrest_lt a.hrest_cap a.hinv)
  refine arm64ExtSound_withCallFam_abi _ ?_ (by simp; rfl) (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl)
    (fun a _ _ => by dsimp only [pkrInt32MergeSpec, gprRegs, aapcs64GprVals]; cases mergeVarintField a.wt a.rest <;> exact Entails.rfl)
    (fun a => by simpa [Arm64EnvCtx.empty, pkrSymAddr] using B.int32_merge a.st a.curLen a.wt a.valPtr a.bufPP a.slPtr a.restPtr a.oldVal a.rest a.hrest_lt a.hrest_cap a.hinv)
  refine arm64ExtSound_withCallFam_abi _ ?_ (by simp; rfl) (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl)
    (fun a _ _ => by dsimp only [pkrDecodeVarintSliceSpec, gprRegs, aapcs64GprVals]; cases decodeVarint a.curBs <;> exact Entails.rfl)
    (fun a => by simpa [Arm64EnvCtx.empty, pkrSymAddr] using B.decode_varint_slice a.st a.curLen a.srPtr a.curPtr a.curBs a.hpos a.hlen a.hcap a.hcond a.hinv)
  refine arm64ExtSound_withCallFam_abi _ (arm64ExtSound_empty _ _ _) (by rfl)
    (fun a => by dsimp only [pkrBytesMergeAbi]; split <;> exact Nat.le_refl _)
    (fun a _ => by dsimp only [pkrBytesMergeAbi]; split <;> exact Entails.rfl)
    (fun a _ _ => by dsimp only [pkrBytesMergeAbi]; split <;> (dsimp only [pkrBytesMergeSpec, gprRegs, aapcs64GprVals]; cases mergeBytes a.wt a.rest <;> exact Entails.rfl))
    (fun a => by
      dsimp only [pkrBytesMergeAbi]; split
      · simpa [Arm64EnvCtx.empty, pkrSymAddr] using B.bytes_merge_2 a.st a.curLen a.wt a.vecPtr a.bufPP a.slPtr a.restPtr a.oldBs a.rest a.hrest_lt a.hrest_cap a.hinv
      · simpa [Arm64EnvCtx.empty, pkrSymAddr] using B.bytes_merge_1 a.st a.curLen a.wt a.vecPtr a.bufPP a.slPtr a.restPtr a.oldBs a.rest a.hrest_lt a.hrest_cap a.hinv)

private def pkrProg (mcs : Nat) : MidProg :=
  MidProg.add MidProg.empty 15
    { fn := protoPreKeyDeser_l2, cc := 0,
      abPred := FrameChunksAbLayoutMin (208 + mcs) 208 protoPreKeyDeser_hints.chunks }

private theorem pkrProgLinked (B : PkrLoopBackend ctx m dqSlice physMin slotsMin stackNeed)
    (hst : 208 + prostDecodeSubStack m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hwire : ProtocolExtWire onExit pl ctx m) :
    Arm64ProgLinked onExit ctx (pkrProg (stackNeed - 208)) (pkrExt B) (pkrStackOf (stackNeed - 208)) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded preKeyRecordDeserializeAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded preKeyRecordDeserializeAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  refine (arm64ProgLinked_empty (pkrExtSound B hst hpl halloc hrt hm hwire)).add rfl ?_
  intro envCtx hSym _ hConv hEnv
  refine Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := protoPreKeyDeser_l2) (fnLo := protoPreKeyDeser_l1)
    rfl (Entails.refl ctx) (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers protoPreKeyDeser_l1
      ProofLib.V4.L2.L2Hints.default (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx) (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch)) ?_
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrWithMin onExit preKeyRecordDeserializeAtom pl ctx
    protoPreKeyDeser_ccTable protoPreKeyDeser_cc protoPreKeyDeser_hints protoPreKeyDeser_l1 envCtx
    (stackNeed - 208) (fun _ => stackNeed - 208) rfl (fun _ h => h) hcode hven
    protoPreKeyDeser_atom_ok protoPreKeyDeser_no_tpidr (fun _ _ => Nat.le_refl _) ?_
    (hDataRefs := ?_) (hSyms := ?_) (hTailTop := Or.inr (Or.inl (by decide +kernel)))
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    have hTarget : pl.isUndefWeakTarget desc.target = false ∧ pl.resolveTarget desc.target desc.addend = (pkrExt B).symAddr desc.sym ∧
        desc.flavor = .sysv ∧ stackNeed - 208 = pkrStackOf (stackNeed - 208) desc.sym := by
      simp only [protoPreKeyDeser_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, by simp [pkrExt, Arm64EnvCtx.empty]; rfl, rfl, rfl⟩
    refine ⟨hTarget.1, ?_⟩
    rw [hTarget.2.1]; rw [hTarget.2.2.1, hTarget.2.2.2] at hSig
    have hCcEq : (pkrExt B).callConvs = protoPreKeyDeser_ccTable := by simp [pkrExt, Arm64EnvCtx.empty]
    exact hEnv desc.sym desc.ccId calleeCc sig spec (by rw [hCcEq]; exact hLk) hSig hCall
  · intro desc hMem
    simp only [protoPreKeyDeser_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl; rw [hSym]; simp [pkrExt, Arm64EnvCtx.empty]; rfl
  · intro desc hMem
    simp only [protoPreKeyDeser_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl <;> (rw [hSym]; simp [pkrExt, Arm64EnvCtx.empty]; rfl)

private theorem pkrExt_push (B : PkrLoopBackend ctx m dqSlice physMin slotsMin stackNeed) (a : BitVec 64 × BitVec 64 × List (BitVec 8) × ProstStackEntry × Nat × Nat) :
    (pkrExt B).calls 13 7 (abiToV4Gpr 7 5 0 (prostDecodeErrorPushCallSpec m.Heap m.Block a.1 .full a.2.1 a.2.2.1 0 [] a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 (176 + Nat.max m.mallocStackNeed m.reallocStackNeed))) :=
  Arm64EnvCtx.withCallFam_self _ _ _ _ a
private theorem pkrExt_dropGlue (B : PkrLoopBackend ctx m dqSlice physMin slotsMin stackNeed) (a : BitVec 64 × Nat × Nat) :
    (pkrExt B).calls 7 6 (abiToV4Gpr 6 1 0 (dropGlueDecodeErrorBoxSpec m.Heap m.Block a.1 4 a.2.1 a.2.2 m.freeStackNeed)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ a)
private theorem pkrExt_dealloc (B : PkrLoopBackend ctx m dqSlice physMin slotsMin stackNeed) (a : BitVec 64 × Nat × Nat × Nat) :
    (pkrExt B).calls 6 2 (abiToV4Gpr 2 3 0 (freeBlockNoRefundSpec m.Heap m.Block a.1 a.2.1 a.2.2.1 a.2.2.2 m.freeStackNeed)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ a))
private theorem pkrExt_errFrom (B : PkrLoopBackend ctx m dqSlice physMin slotsMin stackNeed) (a : BitVec 64 × List (BitVec 8) × Nat × Nat) :
    (pkrExt B).calls 5 5 (abiToV4Gpr 5 1 1 (prostDecodeErrorFromCallSpec m.Heap m.Block a.1 .full a.2.1 a.2.2.1 a.2.2.2 (32 + m.mallocStackNeed))) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ a)))
private theorem pkrExt_varintSlow (B : PkrLoopBackend ctx m dqSlice physMin slotsMin stackNeed) (a : PkrVarintSlowArg B) :
    (pkrExt B).calls 4 4 (abiToV4Gpr 4 1 2 (pkrDecodeVarintSlowSpec m.Heap m.Block B.Heap (stackNeed - 208) physMin slotsMin a.outerPtr a.slPtr a.curPtr dqSlice a.curBs a.st)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ a))))
private theorem pkrExt_skipField (B : PkrLoopBackend ctx m dqSlice physMin slotsMin stackNeed) (a : PkrSkipFieldArg B) :
    (pkrExt B).calls 3 3 (abiToV4Gpr 3 4 1 (pkrSkipFieldSpec m.Heap m.Block B.Heap (stackNeed - 208) physMin slotsMin a.wt a.tag32 a.bufPP a.slPtr a.restPtr dqSlice a.rest a.st)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ a)))))
private theorem pkrExt_int32Merge (B : PkrLoopBackend ctx m dqSlice physMin slotsMin stackNeed) (a : PkrInt32MergeArg B) :
    (pkrExt B).calls 2 1 (abiToV4Gpr 1 3 1 (pkrInt32MergeSpec m.Heap m.Block B.Heap (stackNeed - 208) physMin slotsMin a.wt a.valPtr a.bufPP a.slPtr a.restPtr dqSlice a.oldVal a.rest a.st)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ a))))))
private theorem pkrExt_varintSlice (B : PkrLoopBackend ctx m dqSlice physMin slotsMin stackNeed) (a : PkrVarintSliceArg B) :
    (pkrExt B).calls 1 2 (abiToV4Gpr 2 3 0 (pkrDecodeVarintSliceSpec m.Heap m.Block B.Heap (stackNeed - 208) physMin slotsMin a.srPtr a.curPtr dqSlice a.curBs a.st)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ a)))))))
private theorem pkrExt_bytesMerge (B : PkrLoopBackend ctx m dqSlice physMin slotsMin stackNeed) (a : PkrBytesMergeArg B) :
    (pkrExt B).calls 0 1 (abiToV4Gpr 1 3 1 (pkrBytesMergeAbi B a)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ a))))))))

end PkrV5Env

private structure PkrCtx where
  onExit : ProcessOutcome → Prop
  pl : LinkPlacement
  ctx : SepProp
  hPers : SepPersistent ctx
  m : MallocngIface onExit pl
  dqSlice : Dfrac
  physAvail : Nat
  slotsAvail : Nat
  physNeed : Nat
  slotsNeed : Nat
  stackNeed : Nat
  B : PkrLoopBackend ctx m dqSlice (physAvail - physNeed) (slotsAvail - slotsNeed) stackNeed
  sretPtr : BitVec 64
  slicePtr : BitVec 64
  bs : List (BitVec 8)
  ab : AllocaId → BitVec 64
  hsp0_208 : (ab 0).toNat + 208 ≤ 2 ^ 64
  hsret56 : sretPtr.toNat + 56 ≤ 2 ^ 64
  hs_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64
  hbs_cap : bs.length ≤ FILE_CAP

attribute [local instance] PkrCtx.hPers

private abbrev PkrCtx.sp0 (c : PkrCtx) : BitVec 64 := c.ab 0
private abbrev PkrCtx.physMin (c : PkrCtx) : Nat := c.physAvail - c.physNeed
private abbrev PkrCtx.slotsMin (c : PkrCtx) : Nat := c.slotsAvail - c.slotsNeed
private abbrev PkrCtx.roPts (c : PkrCtx) : SepProp :=
  ptsTo (c.pl.atomAddr cst16_off3e0Atom.id) .discarded cst16_off3e0Atom.bytes

private theorem PkrCtx.curBd (c : PkrCtx) {n : Nat} (hle : n ≤ c.bs.length) :
    (c.slicePtr + BitVec.ofNat 64 (c.bs.length - n)).toNat + n ≤ 2 ^ 64 := by
  have := cursor_advance_bound c.hs_bd (Nat.sub_le c.bs.length n)
  rwa [Nat.sub_sub_self hle] at this

private theorem PkrCtx.curPack (c : PkrCtx) {curBs : List (BitVec 8)} (hle : curBs.length ≤ c.bs.length) :
    (ptsToU64 (c.sp0 + 104#64) .full (c.sp0 + 32#64) ∗
     ptsToU64 (c.sp0 + 32#64) .full (c.slicePtr + BitVec.ofNat 64 (c.bs.length - curBs.length)) ∗
     ptsToU64 (c.sp0 + 40#64) .full (BitVec.ofNat 64 curBs.length)) ⊢
      ProstBufCursorOwn (c.sp0 + 104#64) (c.sp0 + 32#64) (c.slicePtr + BitVec.ofNat 64 (c.bs.length - curBs.length)) curBs :=
  pkr_cur_pack c.sp0 _ curBs (sp0_off_bd c.hsp0_208 (by omega)) (sp0_off_bd c.hsp0_208 (by omega)) (c.curBd hle)

private abbrev PkrCtx.retPost (c : PkrCtx) : List Val → SepProp :=
  fun rets =>
    |==> (midAllocaRes arm64V4Arch.logic protoPreKeyDeser_l2.allocas c.ab ∗
      matchGprList 0 rets fun _ =>
        (preKeyRecordDeserializeSpec c.m c.sretPtr c.slicePtr c.dqSlice c.bs
          c.physAvail c.slotsAvail c.physNeed c.slotsNeed c.stackNeed).post
          { x8 := c.sretPtr, x0 := c.slicePtr, x1 := BitVec.ofNat 64 c.bs.length } {})

private abbrev PkrCtx.bc (c : PkrCtx) : MidBlockCtx arm64V4Arch .erased :=
  { prog := pkrProg (c.stackNeed - 208)
    ext := pkrExt c.B
    cfg := { tlsBase := 0#64 }
    onExit := fun o _ => c.onExit o
    fn := protoPreKeyDeser_l2
    ab := c.ab
    post := c.retPost }

private abbrev PkrCtx.loopInv (c : PkrCtx) (st : PreKeyRecordStructure)
    (s : c.B.State) (curBs : List (BitVec 8)) : SepProp :=
  ptsToUninit c.sp0 32 ∗
  ProstBufCursorOwn (c.sp0 + 104#64) (c.sp0 + 32#64) (c.slicePtr + BitVec.ofNat 64 (c.bs.length - curBs.length)) curBs ∗
  c.B.Field1Own (c.sp0 + 48#64) s st.publicKey ∗ c.B.Field2Own (c.sp0 + 72#64) s st.privateKey ∗
  ptsToU32 (c.sp0 + 96#64) .full st.id ∗ ptsToUninit (c.sp0 + 100#64) 4 ∗ ptsToUninit (c.sp0 + 112#64) 48 ∗
  ptsToUninit c.sretPtr 56 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.B.Heap s ∗ c.roPts

private abbrev PkrCtx.loopState (c : PkrCtx) (st : PreKeyRecordStructure)
    (s : c.B.State) (curBs : List (BitVec 8)) : SepProp :=
  ptsToUninit c.sp0 32 ∗
  ptsToU64 (c.sp0 + 32#64) .full (c.slicePtr + BitVec.ofNat 64 (c.bs.length - curBs.length)) ∗
  ptsToU64 (c.sp0 + 40#64) .full (BitVec.ofNat 64 curBs.length) ∗
  ptsToU64 (c.sp0 + 104#64) .full (c.sp0 + 32#64) ∗
  c.B.Field1Own (c.sp0 + 48#64) s st.publicKey ∗ c.B.Field2Own (c.sp0 + 72#64) s st.privateKey ∗
  ptsToU32 (c.sp0 + 96#64) .full st.id ∗ ptsToUninit (c.sp0 + 100#64) 4 ∗ ptsToUninit (c.sp0 + 112#64) 48 ∗
  ptsToUninit c.sretPtr 56 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.B.Heap s ∗ c.roPts

private theorem pkr_res_post (c : PkrCtx) (res : Except SignalProtocolError PreKeyRecord) (pa sa : Nat)
    (hres : res = PreKeyRecord.deserialize c.bs) (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (PreKeyRecordResultOwn c.m.Block c.sretPtr res ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa ∗ c.roPts) ⊢
      matchGprList 0 [] fun _ =>
        (preKeyRecordDeserializeSpec c.m c.sretPtr c.slicePtr c.dqSlice c.bs
          c.physAvail c.slotsAvail c.physNeed c.slotsNeed c.stackNeed).post
          { x8 := c.sretPtr, x0 := c.slicePtr, x1 := BitVec.ofNat 64 c.bs.length } {} := by
  dsimp only [matchGprList, preKeyRecordDeserializeSpec]
  rw [hres]
  refine Entails.trans (by sep_cancel : _ ⊢ PreKeyRecordResultOwn c.m.Block c.sretPtr (PreKeyRecord.deserialize c.bs) ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ?_
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl

private theorem unpack_ex1 {α : Type} {φ : α → Prop} {F : α → SepProp} {R Q : SepProp}
    (h : ∀ a, φ a → (F a ∗ R) ⊢ Q) :
    ((∃ₛ a : α, ⌜φ a⌝ ∗ F a) ∗ R) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun a => ?_
  rw [AtomSep.sepConj_assoc]
  exact pure_sepConj_elim_left (h a)

private theorem unpack_ex2 {α β : Type} {φ : α → β → Prop} {F : α → β → SepProp} {R Q : SepProp}
    (h : ∀ a b, φ a b → (F a b ∗ R) ⊢ Q) :
    ((∃ₛ a : α, ∃ₛ b : β, ⌜φ a b⌝ ∗ F a b) ∗ R) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun a => ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun b => ?_
  rw [AtomSep.sepConj_assoc]
  exact pure_sepConj_elim_left (h a b)

private theorem pkr_forget_cursor (sp0 ptr : BitVec 64) (curBs : List (BitVec 8)) :
    (ptsToUninit sp0 32 ∗ ProstBufCursorOwn (sp0 + 104#64) (sp0 + 32#64) ptr curBs ∗ ptsToUninit (sp0 + 100#64) 4) ⊢
    |==> (ptsToUninit sp0 48 ∗ ptsToUninit (sp0 + 100#64) 12) := by
  dsimp only [ProstBufCursorOwn, SliceRefOwn]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h48 : (ptsToUninit sp0 32 ∗ ptsToU64 (sp0 + 32#64) .full ptr ∗ ptsToU64 (sp0 + 40#64) .full (BitVec.ofNat 64 curBs.length)) ⊢
      |==> ptsToUninit sp0 48 :=
    bupd_join_u (bupd_intro (ptsToUninit sp0 32))
      (bupd_join_u (bupd_u64 (sp0 + 32#64) ptr) (bupd_u64 (sp0 + 40#64) _))
  have h12 : (ptsToUninit (sp0 + 100#64) 4 ∗ ptsToU64 (sp0 + 104#64) .full (sp0 + 32#64)) ⊢
      |==> ptsToUninit (sp0 + 100#64) 12 :=
    bupd_join_u (bupd_intro (ptsToUninit (sp0 + 100#64) 4)) (bupd_u64 (sp0 + 104#64) _)
  exact Entails.trans (by sep_perm) (ProofLib.Arm64.V5.bupd_sep_pair h48 h12)

private theorem pkr_forget_cursor_err (sp0 : BitVec 64) :
    (ptsToUninit sp0 32 ∗ ptsToUninit (sp0 + 32#64) 16 ∗ ptsToUninit (sp0 + 100#64) 4 ∗
     ptsToU64 (sp0 + 104#64) .full (sp0 + 32#64)) ⊢
    |==> (ptsToUninit sp0 48 ∗ ptsToUninit (sp0 + 100#64) 12) := by
  have h48 : (ptsToUninit sp0 32 ∗ ptsToUninit (sp0 + 32#64) 16) ⊢ |==> ptsToUninit sp0 48 := by
    rw [← ptsToUninit_add (addr := sp0) (m := 32) (n := 16) (by omega)]; exact bupd_intro _
  have h12 : (ptsToUninit (sp0 + 100#64) 4 ∗ ptsToU64 (sp0 + 104#64) .full (sp0 + 32#64)) ⊢
      |==> ptsToUninit (sp0 + 100#64) 12 :=
    bupd_join_u (bupd_intro (ptsToUninit (sp0 + 100#64) 4)) (bupd_u64 (sp0 + 104#64) _)
  exact Entails.trans (by sep_perm) (ProofLib.Arm64.V5.bupd_sep_pair h48 h12)

private theorem pkr_ok27 (c : PkrCtx) (st : PreKeyRecordStructure) (pubCap privCap : Nat)
    (pubBuf privBuf : BitVec 64) (pad4 : List (BitVec 8)) (pa sa : Nat)
    (hres : PreKeyRecord.deserialize c.bs = .ok ⟨st⟩) (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa)
    (hpad4 : pad4.length = 4)
    (hpub : st.publicKey.length ≤ pubCap ∧ pubCap < 2 ^ 63 ∧ pubBuf ≠ 0#64 ∧ pubBuf.toNat + pubCap ≤ 2 ^ 64)
    (hpriv : st.privateKey.length ≤ privCap ∧ privCap < 2 ^ 63 ∧ privBuf ≠ 0#64 ∧ privBuf.toNat + privCap ≤ 2 ^ 64) :
    (|==> (ptsToUninit c.sp0 16 ∗ ptsTo (c.sp0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 st.privateKey.length) ++ leBytes32 st.id ++ pad4) ∗
     ptsToUninit (c.sp0 + 32#64) 128 ∗ ptsToUninit c.sretPtr 56 ∗
     (if pubCap = 0 then emp else ptsTo pubBuf .full st.publicKey ∗ ptsToUninit (pubBuf + BitVec.ofNat 64 st.publicKey.length) (pubCap - st.publicKey.length) ∗ c.m.Block pubBuf pubCap) ∗
     (if privCap = 0 then emp else ptsTo privBuf .full st.privateKey ∗ ptsToUninit (privBuf + BitVec.ofNat 64 st.privateKey.length) (privCap - st.privateKey.length) ∗ c.m.Block privBuf privCap) ∗
     ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa ∗ c.roPts)) ⊢
      c.bc.wpBlk 27
        [.int .w64 (BitVec.ofNat 64 pubCap), .int .w64 pubBuf, .int .w64 c.sretPtr, .int .w64 privBuf,
         .v128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 st.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 privCap)) 0)] := by
  have hsret_sp : ptsToUninit c.sretPtr 56 =
      (ptsToUninit c.sretPtr 8 ∗ ptsToUninit (c.sretPtr + 8#64) 8 ∗ ptsToUninit (c.sretPtr + 16#64) 16 ∗
       ptsToUninit (c.sretPtr + 32#64) 8 ∗ ptsToUninit (c.sretPtr + 40#64) 16) := by
    rw [show ptsToUninit c.sretPtr 56 = ptsToUninit (c.sretPtr + 0#64) (56 - 0) by rw [BitVec.add_zero],
      uninit_split c.sretPtr 0 8 56 (by omega) c.hsret56, uninit_split c.sretPtr 8 8 56 (by omega) c.hsret56,
      uninit_split c.sretPtr 16 16 56 (by omega) c.hsret56, uninit_split c.sretPtr 32 8 56 (by omega) c.hsret56,
      BitVec.add_zero]
  prog_enter
  refine bupd_step Entails.rfl ?_
  rw [hsret_sp]
  prog_steps_block
  rw [encodeLE_decodeLE_16 (by simp [hpad4])]
  simp only [Val.encodeLE, Val.as64, Val.as128]
  rw [le128_roundtrip (by simp)]
  have hsp160 : (c.ab 0).toNat + 160 ≤ 2 ^ 64 := by have := c.hsp0_208; omega
  dsimp only [PkrCtx.retPost]
  prog_reclaim
  change (_ ∗ ptsToU64 (c.sretPtr + 32#64) .full privBuf ∗ _ ∗ ptsToU64 (c.sretPtr + 8#64) .full pubBuf ∗
    ptsToU64 c.sretPtr .full (BitVec.ofNat 64 pubCap) ∗ _) ⊢ _
  sep_rw [pack_ok_sret c.m.Block c.sretPtr c.hsret56 pubCap privCap pubBuf privBuf st pad4 hpad4 hpub hpriv]
  exact Entails.trans (by sep_perm) (pkr_res_post c (.ok ⟨st⟩) pa sa hres.symm hpa hsa)

private theorem pkr_err37 (c : PkrCtx) (errBox : BitVec 64) (pa sa : Nat)
    (hres : PreKeyRecord.deserialize c.bs = .error .invalidProtobufEncoding)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (ptsToUninit c.sp0 160 ∗ ptsToUninit c.sretPtr 56 ∗ ProstDecodeErrorBoxOwn c.m.Block 4 errBox ∗
     ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa ∗ c.roPts) ⊢
      c.bc.wpBlk 37 [.int .w64 errBox, .int .w64 c.sretPtr] := by
  have hsp16 : ptsToUninit c.sp0 160 = (ptsToUninit c.sp0 16 ∗ ptsToUninit (c.sp0 + 16#64) 144) :=
    ptsToUninit_add (addr := c.sp0) (m := 16) (n := 144) (by omega)
  have hsr_sp : ptsToUninit c.sretPtr 56 =
      (ptsToUninit c.sretPtr 16 ∗ ptsToUninit (c.sretPtr + 16#64) 24 ∗ ptsToUninit (c.sretPtr + 40#64) 16) := by
    rw [show ptsToUninit c.sretPtr 56 = ptsToUninit (c.sretPtr + 0#64) (56 - 0) by rw [BitVec.add_zero],
      uninit_split c.sretPtr 0 16 56 (by omega) c.hsret56, uninit_split c.sretPtr 16 24 56 (by omega) c.hsret56,
      BitVec.add_zero]
  rw [hsp16, hsr_sp]
  dsimp only [PkrCtx.roPts]; rw [cst16_off3e0_bytes_eq]
  prog_enter
  prog_materialize c.sp0
  intro sc16 hsc16
  prog_materialize (c.sretPtr + 16#64)
  intro mid24 hmid24
  prog_ext_call! (pkrExt_dropGlue c.B (errBox, pa, sa)) => _
  prog_steps_block
  simp only [List.drop_zero, List.take_of_length_le (by omega : sc16.length ≤ 16)]
  rw [encodeLE_decodeLE_16 hsc16, encodeLE_decodeLE_16 (by simp)]
  have hsp160 : (c.ab 0).toNat + 160 ≤ 2 ^ 64 := by have := c.hsp0_208; omega
  dsimp only [PkrCtx.retPost]
  prog_reclaim
  sep_rw [pack_err_sret c.m.Block c.sretPtr c.hsret56 mid24 sc16 hmid24 hsc16]
  refine Entails.trans ?_ (pkr_res_post c (.error .invalidProtobufEncoding) pa sa hres.symm hpa hsa)
  dsimp only [PkrCtx.roPts]; rw [cst16_off3e0_bytes_eq]; sep_perm

private theorem pkr_err33_bupd (c : PkrCtx) (errBox : BitVec 64) (st : PreKeyRecordStructure) (pa sa : Nat)
    (hres : PreKeyRecord.deserialize c.bs = .error .invalidProtobufEncoding)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (|==> (ptsToUninit c.sp0 48 ∗ RustVecU8Own c.m.Block (c.sp0 + 48#64) .full st.publicKey ∗
     RustVecU8Own c.m.Block (c.sp0 + 72#64) .full st.privateKey ∗ ptsToU32 (c.sp0 + 96#64) .full st.id ∗
     ptsToUninit (c.sp0 + 100#64) 60 ∗ ptsToUninit c.sretPtr 56 ∗ ProstDecodeErrorBoxOwn c.m.Block 4 errBox ∗
     ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa ∗ c.roPts)) ⊢
      c.bc.wpBlk 33 [.int .w64 errBox, .int .w64 c.sretPtr] := by
  prog_enter
  refine bupd_step Entails.rfl ?_
  refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own c.m.Block (c.sp0 + 48#64) .full st.publicKey ∗ _)
    (unpack_rustVecU8 fun pubCap pubBuf hpubP => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own c.m.Block (c.sp0 + 72#64) .full st.privateKey ∗ _)
    (unpack_rustVecU8 fun privCap privBuf hprivP => ?_)
  have hjoin_all : (ptsToUninit c.sp0 48 ∗ ptsToU64 (c.sp0 + 48#64) .full (BitVec.ofNat 64 pubCap) ∗
      ptsToU64 (c.sp0 + 56#64) .full pubBuf ∗ ptsToU64 (c.sp0 + 64#64) .full (BitVec.ofNat 64 st.publicKey.length) ∗
      ptsToU64 (c.sp0 + 72#64) .full (BitVec.ofNat 64 privCap) ∗ ptsToU64 (c.sp0 + 80#64) .full privBuf ∗
      ptsToU64 (c.sp0 + 88#64) .full (BitVec.ofNat 64 st.privateKey.length) ∗
      ptsToU32 (c.sp0 + 96#64) .full st.id ∗ ptsToUninit (c.sp0 + 100#64) 60) ⊢ |==> ptsToUninit c.sp0 160 :=
    bupd_join_u (bupd_intro (ptsToUninit c.sp0 48))
      (bupd_join_u (bupd_u64 (c.sp0 + 48#64) _)
      (bupd_join_u (bupd_u64 (c.sp0 + 56#64) pubBuf)
      (bupd_join_u (bupd_u64 (c.sp0 + 64#64) _)
      (bupd_join_u (bupd_u64 (c.sp0 + 72#64) _)
      (bupd_join_u (bupd_u64 (c.sp0 + 80#64) privBuf)
      (bupd_join_u (bupd_u64 (c.sp0 + 88#64) _)
      (bupd_join_u (bupd_u32 (c.sp0 + 96#64) st.id) (bupd_intro (ptsToUninit (c.sp0 + 100#64) 60)))))))))
  have hB35 : (ptsToUninit c.sp0 160 ∗
      (if privCap = 0 then emp else ptsTo privBuf .full st.privateKey ∗ ptsToUninit (privBuf + BitVec.ofNat 64 st.privateKey.length) (privCap - st.privateKey.length) ∗ c.m.Block privBuf privCap) ∗
      ptsToUninit c.sretPtr 56 ∗ ProstDecodeErrorBoxOwn c.m.Block 4 errBox ∗
      ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa ∗ c.roPts) ⊢
      c.bc.wpBlk 35 [.int .w64 errBox, .int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 privCap), .int .w64 privBuf] := by
    prog_steps_block
    by_cases hc0 : privCap = 0
    · subst hc0
      prog_branch_true by rfl
      simp only [↓reduceIte]
      exact Entails.trans (by sep_perm) (pkr_err37 c errBox pa sa hres hpa hsa)
    · have hne : (BitVec.ofNat 64 privCap == 0#64) = false :=
        Bool.eq_false_iff.mpr fun h => hc0 ((ofNat64_eq_zero_iff (by omega)).mp h)
      prog_branch_false by exact hne
      simp only [hc0, ↓reduceIte]
      prog_steps_block
      refine Entails.trans (by sep_perm) (bupd_rw_sep (vec_buf_to_uninit c.m.Block privBuf privCap st.privateKey hprivP.2.1 hprivP.2.2.1) ?_)
      prog_ext_call! (pkrExt_dealloc c.B (privBuf, privCap, pa, sa)) => _
      · exact ⟨rfl, hprivP.2.2.2.1⟩
      prog_steps_block
      dsimp only
      exact Entails.trans (by sep_perm) (pkr_err37 c errBox pa sa hres hpa hsa)
  have : BlockAbsorbsBupd protoPreKeyDeser_l2 35 false := ⟨by decide +kernel⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  by_cases hc0 : pubCap = 0
  · subst hc0
    prog_branch_true by rfl
    simp only [↓reduceIte]
    refine Entails.trans (by sep_perm) (bupd_rw_sep hjoin_all ?_)
    exact Entails.trans (by sep_perm) hB35
  · have hne : (BitVec.ofNat 64 pubCap == 0#64) = false :=
      Bool.eq_false_iff.mpr fun h => hc0 ((ofNat64_eq_zero_iff (by omega)).mp h)
    prog_branch_false by exact hne
    simp only [hc0, ↓reduceIte]
    prog_steps_block
    refine Entails.trans (by sep_perm) (bupd_rw_sep (vec_buf_to_uninit c.m.Block pubBuf pubCap st.publicKey hpubP.2.1 hpubP.2.2.1) ?_)
    prog_ext_call! (pkrExt_dealloc c.B (pubBuf, pubCap, pa, sa)) => _
    · exact ⟨rfl, hpubP.2.2.2.1⟩
    prog_steps_block
    dsimp only
    refine Entails.trans (by sep_perm) (bupd_rw_sep hjoin_all ?_)
    exact Entails.trans (by sep_perm) hB35

private theorem pkr_push44 (c : PkrCtx) (errBox msgPtr fieldPtr fieldLen : BitVec 64)
    (st : PreKeyRecordStructure) (pa sa : Nat)
    (hres : PreKeyRecord.deserialize c.bs = .error .invalidProtobufEncoding)
    (hpa : c.physMin + 2200000 ≤ pa) (hsa : c.slotsMin + 36 ≤ sa) :
    (|==> (ptsToUninit c.sp0 48 ∗ RustVecU8Own c.m.Block (c.sp0 + 48#64) .full st.publicKey ∗
     RustVecU8Own c.m.Block (c.sp0 + 72#64) .full st.privateKey ∗ ptsToU32 (c.sp0 + 96#64) .full st.id ∗
     ptsToUninit (c.sp0 + 100#64) 12 ∗ ptsToU64 (c.sp0 + 112#64) .full errBox ∗ ptsToUninit (c.sp0 + 120#64) 40 ∗
     ProstDecodeErr0Own c.m.Block errBox ∗ ptsToUninit c.sretPtr 56 ∗
     ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa ∗ c.roPts)) ⊢
      c.bc.wpBlk 44 [.int .w64 (c.sp0 + 112#64), .int .w64 msgPtr, .int .w64 c.sretPtr, .int .w64 (c.sp0 + 160#64),
        .int .w64 21#64, .int .w64 fieldPtr, .int .w64 fieldLen] := by
  obtain ⟨hbud, hcap4, hpa_af, hsa_af⟩ := prostPush0_facts (by omega : 2200000 ≤ pa) (by omega : 36 ≤ sa)
  prog_enter
  refine bupd_step Entails.rfl ?_
  refine Entails.trans (by sep_perm : _ ⊢ ProstDecodeErr0Own c.m.Block errBox ∗ _)
    (unpack_err0 fun kindBytes hkind => ?_)
  let entry : ProstStackEntry := ⟨msgPtr, 21#64, fieldPtr, fieldLen⟩
  refine wpProgOps_call_ext_gpr0 (xs := [c.sp0 + 112#64, msgPtr, 21#64, fieldPtr, fieldLen])
    rfl (pkrExt_push c.B (c.sp0 + 112#64, errBox, kindBytes, entry, pa, sa)) rfl rfl
    (F := ptsToUninit c.sp0 48 ∗ RustVecU8Own c.m.Block (c.sp0 + 48#64) .full st.publicKey ∗
      RustVecU8Own c.m.Block (c.sp0 + 72#64) .full st.privateKey ∗ ptsToU32 (c.sp0 + 96#64) .full st.id ∗
      ptsToUninit (c.sp0 + 100#64) 12 ∗ ptsToUninit (c.sp0 + 120#64) 40 ∗
      ptsToUninit c.sretPtr 56 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.roPts)
    (by
      dsimp only [prostDecodeErrorPushCallSpec, gprRegs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      exact Entails.trans (by sep_perm)
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, hbud⟩ Entails.rfl))) ?_
  dsimp only [prostDecodeErrorPushCallSpec, gprRegs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  prog_steps_block
  have hforget : (ptsToUninit (c.sp0 + 100#64) 12 ∗ ptsToU64 (c.sp0 + 112#64) .full errBox ∗ ptsToUninit (c.sp0 + 120#64) 40) ⊢
      |==> ptsToUninit (c.sp0 + 100#64) 60 :=
    bupd_join_u (bupd_intro (ptsToUninit (c.sp0 + 100#64) 12))
      (bupd_join_u (bupd_u64 (c.sp0 + 112#64) _) (bupd_intro (ptsToUninit (c.sp0 + 120#64) 40)))
  refine Entails.trans ?_
    (pkr_err33_bupd c errBox st (prostPushPhysAfter 0 0 pa) (prostPushSlotsAfter 0 0 sa) hres (by omega) (by omega))
  refine Entails.trans (by sep_perm) (bupd_rew1 hforget ?_)
  sep_rw [prostDecodeErrInner_to_box4 c.m.Block errBox [entry] hkind (by rw [hcap4] : prostPushCapAfter 0 0 ≤ 4)]
  sep_perm

private theorem pkr_from32 (c : PkrCtx) (k : Nat)
    (st : PreKeyRecordStructure) (pa sa : Nat)
    (hres : PreKeyRecord.deserialize c.bs = .error .invalidProtobufEncoding)
    (hk11 : k < 11)
    (hpa : c.physMin + 2200000 ≤ pa) (hsa : c.slotsMin + 36 ≤ sa) :
    (|==> (ptsToUninit c.sp0 48 ∗ RustVecU8Own c.m.Block (c.sp0 + 48#64) .full st.publicKey ∗
     RustVecU8Own c.m.Block (c.sp0 + 72#64) .full st.privateKey ∗ ptsToU32 (c.sp0 + 96#64) .full st.id ∗
     ptsToUninit (c.sp0 + 100#64) 12 ∗ ptsToU64 (c.sp0 + 112#64) .full (speTagBaseWord + BitVec.ofNat 64 k) ∗
     ptsToUninit (c.sp0 + 120#64) 40 ∗
     ptsToUninit c.sretPtr 56 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa ∗ c.roPts)) ⊢
      c.bc.wpBlk 32 [.int .w64 c.sretPtr, .int .w64 (c.sp0 + 160#64)] := by
  have hc72 := prostCost72_bounds
  prog_enter; refine bupd_step Entails.rfl ?_
  prog_materialize (c.sp0 + 120#64); intro pad40 hpad40
  let kindBs := leBytes64 (speTagBaseWord + BitVec.ofNat 64 k) ++ pad40
  have hkind_no : ProstKindNonOwning kindBs := prostKindNonOwning_of_word pad40 hpad40 hk11 rfl
  have hkind_len : kindBs.length = 48 := by simp [kindBs, hpad40]
  have hcomb : (ptsToU64 (c.sp0 + 112#64) .full (speTagBaseWord + BitVec.ofNat 64 k) ∗ ptsTo (c.sp0 + 120#64) .full pad40) ⊢
      ptsTo (c.sp0 + 112#64) .full kindBs := by
    rw [show kindBs = leBytes64 (speTagBaseWord + BitVec.ofNat 64 k) ++ pad40 from rfl, ptsTo_append (by simp [hpad40])]
    simp only [leBytes64_length, BitVec.add_assoc]; exact Entails.rfl
  sep_rw [hcomb]; prog_steps_block
  prog_ext_call! (pkrExt_errFrom c.B (c.sp0 + 112#64, kindBs, pa, sa)) => errBox
  · dsimp only; exact ⟨rfl, sp0_off_bd c.hsp0_208 (by omega), hkind_len, by omega, by omega⟩
  apply pkr_to_blk
  dsimp only [envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have hforget : (ptsToUninit (c.sp0 + 100#64) 12 ∗ ptsTo (c.sp0 + 112#64) .full kindBs) ⊢ |==> ptsToUninit (c.sp0 + 100#64) 60 :=
    bupd_join_u (bupd_intro (ptsToUninit (c.sp0 + 100#64) 12)) (bupd_u (a := c.sp0 + 112#64) hkind_len)
  refine Entails.trans ?_
    (pkr_err33_bupd c errBox st (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) hres (by omega) (by omega))
  refine Entails.trans (by sep_perm) (bupd_rew1 hforget ?_)
  sep_rw [prostDecodeErrInner_to_box4 c.m.Block errBox (c := 0) [] hkind_no (by decide +kernel)]
  sep_perm

private theorem pkr_key_err (c : PkrCtx) (k : Nat) (st : PreKeyRecordStructure) (s : c.B.State)
    (curLen : Nat) (restPtr : BitVec 64) (rest : List (BitVec 8))
    (hk11 : k < 11) (hcur_pos : 0 < curLen) (hs_inv : c.B.Inv s curLen)
    (hres : PreKeyRecord.deserialize c.bs = .error .invalidProtobufEncoding)
    {T : SepProp} (h40 : T ⊢ |==> ptsToUninit (c.sp0 + 120#64) 40) :
    (ptsToUninit c.sp0 32 ∗ ProstBufCursorOwn (c.sp0 + 104#64) (c.sp0 + 32#64) restPtr rest ∗
     c.B.Field1Own (c.sp0 + 48#64) s st.publicKey ∗ c.B.Field2Own (c.sp0 + 72#64) s st.privateKey ∗
     ptsToU32 (c.sp0 + 96#64) .full st.id ∗ ptsToUninit (c.sp0 + 100#64) 4 ∗
     ptsToU64 (c.sp0 + 112#64) .full (speTagBaseWord + BitVec.ofNat 64 k) ∗ T ∗
     ptsToUninit c.sretPtr 56 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.B.Heap s ∗ c.roPts) ⊢
      c.bc.wpBlk 32 [.int .w64 c.sretPtr, .int .w64 (c.sp0 + 160#64)] := by
  sep_rw [c.B.field1_to_own (c.sp0 + 48#64) s st.publicKey]
  sep_rw [c.B.field2_to_own (c.sp0 + 72#64) s st.privateKey]
  sep_rw [c.B.exit_err_heap s curLen hcur_pos hs_inv]
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ pa, ∃ₛ sa, ⌜c.physMin + 2200000 ≤ pa ∧ c.slotsMin + 36 ≤ sa⌝ ∗ c.m.Heap pa sa) ∗ _)
    (unpack_ex2 fun pa sa ⟨hpa, hsa⟩ => ?_)
  refine Entails.trans ?_ (pkr_from32 c k st pa sa hres hk11 hpa hsa)
  exact Entails.trans (by sep_perm) (bupd_rew2 (pkr_forget_cursor c.sp0 restPtr rest) h40 (by sep_perm))

private theorem pkr_loop_b3 (c : PkrCtx) (st : PreKeyRecordStructure) (s : c.B.State)
    (curBs : List (BitVec 8))
    (hcur_le : curBs.length ≤ c.bs.length)
    (hs_inv : c.B.Inv s curBs.length)
    (hloop_eq : pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField curBs.length st curBs) =
      PreKeyRecord.deserialize c.bs)
    (hLoop4 : curBs ≠ [] → c.loopState st s curBs ⊢
        c.bc.wpBlk 4 [.int .w64 c.sretPtr, .int .w64 (c.sp0 + 48#64), .int .w64 (c.sp0 + 160#64),
          .int .w64 (BitVec.ofNat 64 curBs.length), .int .w64 (c.sp0 + 40#64), .int .w64 (c.sp0 + 32#64)]) :
    c.loopInv st s curBs ⊢
      c.bc.wpBlk 3 [.int .w64 c.sretPtr, .int .w64 (c.sp0 + 48#64), .int .w64 (c.sp0 + 160#64)] := by
  dsimp only [PkrCtx.loopInv, ProstBufCursorOwn, SliceRefOwn]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  by_cases hempty : curBs = []
  · subst hempty
    prog_branch_true by rfl
    have hres : PreKeyRecord.deserialize c.bs = .ok ⟨st⟩ := by rw [← hloop_eq]; rfl
    sep_rw [c.B.field1_to_own (c.sp0 + 48#64) s st.publicKey]
    sep_rw [c.B.field2_to_own (c.sp0 + 72#64) s st.privateKey]
    sep_rw [c.B.exit_ok_heap s hs_inv]
    refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ pa, ∃ₛ sa, ⌜c.physMin ≤ pa ∧ c.slotsMin ≤ sa⌝ ∗ c.m.Heap pa sa) ∗ _)
      (unpack_ex2 fun pa sa ⟨hpa, hsa⟩ => ?_)
    refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own c.m.Block (c.sp0 + 48#64) .full st.publicKey ∗ _)
      (unpack_rustVecU8 fun pubCap pubBuf hpubP => ?_)
    refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own c.m.Block (c.sp0 + 72#64) .full st.privateKey ∗ _)
      (unpack_rustVecU8 fun privCap privBuf hprivP => ?_)
    rw [ptsToUninit_add (addr := c.sp0) (m := 16) (n := 16) (by have := c.hsp0_208; omega)]
    prog_enter; prog_materialize (c.sp0 + 100#64); intro pad4 hpad4
    have h64_16 : (ptsToU64 (c.sp0 + 64#64) .full (BitVec.ofNat 64 st.publicKey.length) ∗
        ptsToU64 (c.sp0 + 72#64) .full (BitVec.ofNat 64 privCap)) ⊢
        ptsTo (c.sp0 + 64#64) .full (leBytes64 (BitVec.ofNat 64 st.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 privCap)) := by
      rw [ptsToU64_pair_eq, BitVec.add_assoc]; exact Entails.rfl
    sep_rw [h64_16]; sep_rw [pkr_pack_88_16 c.sp0 (BitVec.ofNat 64 st.privateKey.length) st.id pad4 hpad4]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block
    prog_branch_true by
      have hpub_lt := hpubP.2.2.1; rw [bne_iff_ne]; intro h
      have htn := congrArg BitVec.toNat h; rw [BitVec.toNat_add] at htn; simp at htn; omega
    rw [encodeLE_decodeLE_16 (by simp [hpad4])]
    have hjoin : (ptsToU64 (c.sp0 + 32#64) .full (c.slicePtr + BitVec.ofNat 64 (c.bs.length - 0)) ∗
        ptsToU64 (c.sp0 + 40#64) .full 0#64 ∗ ptsToU64 (c.sp0 + 48#64) .full (BitVec.ofNat 64 pubCap) ∗
        ptsToU64 (c.sp0 + 56#64) .full pubBuf ∗
        ptsTo (c.sp0 + 64#64) .full (leBytes64 (BitVec.ofNat 64 st.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 privCap)) ∗
        ptsToU64 (c.sp0 + 80#64) .full privBuf ∗
        ptsTo (c.sp0 + 88#64) .full (leBytes64 (BitVec.ofNat 64 st.privateKey.length) ++ leBytes32 st.id ++ pad4) ∗
        ptsToU64 (c.sp0 + 104#64) .full (c.sp0 + 32#64) ∗ ptsToUninit (c.sp0 + 112#64) 48) ⊢
        |==> ptsToUninit (c.sp0 + 32#64) 128 :=
      bupd_join_u (bupd_u64 (c.sp0 + 32#64) _)
        (bupd_join_u (bupd_u64 (c.sp0 + 40#64) _)
        (bupd_join_u (bupd_u64 (c.sp0 + 48#64) _)
        (bupd_join_u (bupd_u64 (c.sp0 + 56#64) _)
        (bupd_join_u (bupd_u (a := c.sp0 + 64#64) (n := 16) (by simp))
        (bupd_join_u (bupd_u64 (c.sp0 + 80#64) _)
        (bupd_join_u (bupd_u (a := c.sp0 + 88#64) (n := 16) (by simp [hpad4]))
        (bupd_join_u (bupd_u64 (c.sp0 + 104#64) _) (bupd_intro (ptsToUninit (c.sp0 + 112#64) 48)))))))))
    refine Entails.trans ?_ (pkr_ok27 c st pubCap privCap pubBuf privBuf pad4 pa sa hres hpa hsa hpad4
      ⟨hpubP.2.1, hpubP.2.2.1, hpubP.2.2.2.1, hpubP.2.2.2.2⟩
      ⟨hprivP.2.1, hprivP.2.2.1, hprivP.2.2.2.1, hprivP.2.2.2.2⟩)
    exact Entails.trans (by sep_perm) (bupd_rew1 hjoin (by sep_perm))
  · prog_branch_false by
      have hpos : curBs.length ≠ 0 := fun h => hempty (List.eq_nil_of_length_eq_zero h)
      have hlt : curBs.length < 2 ^ 64 := by have := c.hbs_cap; unfold FILE_CAP at this; omega
      exact Bool.eq_false_iff.mpr fun h => hpos ((ofNat64_eq_zero_iff hlt).mp h)
    exact Entails.trans (by dsimp only [PkrCtx.loopState]; sep_cancel) (hLoop4 hempty)

private theorem pkr_loop_b12 (c : PkrCtx) (st : PreKeyRecordStructure) (s : c.B.State)
    (curBs rest : List (BitVec 8)) (key : BitVec 64)
    (hcur_ne : curBs ≠ []) (hcur_le : curBs.length ≤ c.bs.length)
    (hdec : decodeVarint curBs = some (key, rest))
    (hrest_lt : rest.length + 1 ≤ curBs.length)
    (hrest_drop : rest = c.bs.drop (c.bs.length - rest.length))
    (hs_inv : c.B.Inv s curBs.length)
    (hloop_eq : pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField curBs.length st curBs) =
      PreKeyRecord.deserialize c.bs)
    (hB3 : ∀ st' s' (nextBs : List (BitVec 8)), nextBs.length ≤ rest.length →
      nextBs = c.bs.drop (c.bs.length - nextBs.length) → c.B.Inv s' nextBs.length →
      pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField nextBs.length st' nextBs) =
        PreKeyRecord.deserialize c.bs →
      c.loopInv st' s' nextBs ⊢
        c.bc.wpBlk 3 [.int .w64 c.sretPtr, .int .w64 (c.sp0 + 48#64), .int .w64 (c.sp0 + 160#64)]) :
    c.loopInv st s rest ⊢
      c.bc.wpBlk 12 [.int .w64 key, .int .w64 c.sretPtr, .int .w64 (c.sp0 + 48#64), .int .w64 (c.sp0 + 160#64)] := by
  have hbs_lt : c.bs.length < 2 ^ 64 := by have := c.hbs_cap; unfold FILE_CAP at this; omega
  have hcur_pos : 0 < curBs.length := List.length_pos_iff.mpr hcur_ne
  have hcur_cap : curBs.length ≤ FILE_CAP := le_trans hcur_le c.hbs_cap
  have hrest_le : rest.length ≤ c.bs.length := by omega
  have hrest_cap : rest.length ≤ FILE_CAP := by omega
  let restPtr := c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length)
  have hsplit_u48_8_8_32 : ptsToUninit (c.sp0 + 112#64) 48 =
      (ptsToUninit (c.sp0 + 112#64) 8 ∗ ptsToUninit (c.sp0 + 120#64) 8 ∗ ptsToUninit (c.sp0 + 128#64) 32) := by
    rw [show ptsToUninit (c.sp0 + 112#64) 48 = ptsToUninit (c.sp0 + 112#64) (8 + 40) from rfl,
      ptsToUninit_add (addr := c.sp0 + 112#64) (m := 8) (n := 40) (by omega),
      show ptsToUninit (c.sp0 + 112#64 + 8#64) 40 = ptsToUninit (c.sp0 + 120#64) (8 + 32) by simp [BitVec.add_assoc],
      ptsToUninit_add (addr := c.sp0 + 120#64) (m := 8) (n := 32) (by omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsplit_u48_8_40 : ptsToUninit (c.sp0 + 112#64) 48 =
      (ptsToUninit (c.sp0 + 112#64) 8 ∗ ptsToUninit (c.sp0 + 120#64) 40) := by
    rw [show ptsToUninit (c.sp0 + 112#64) 48 = ptsToUninit (c.sp0 + 112#64) (8 + 40) from rfl,
      ptsToUninit_add (addr := c.sp0 + 112#64) (m := 8) (n := 40) (by omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [PkrCtx.loopInv]
  prog_steps_block
  by_cases hhi : 2 ^ 32 ≤ key.toNat
  · prog_branch_true by exact lsr32_bne_zero_iff.mpr hhi
    have hres : PreKeyRecord.deserialize c.bs = .error .invalidProtobufEncoding := by
      rw [← hloop_eq, decodeLoop_step_key_none _ hcur_ne (decodeKey_of_ge32 hdec hhi)]; rfl
    rw [hsplit_u48_8_8_32]; prog_steps_block; prog_steps_block; simp only [Val.encodeLE, Val.as64]
    rw [show (9223372036854775812#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 4 by decide +kernel]
    refine Entails.trans ?_ (pkr_key_err c 4 st s curBs.length restPtr rest (by omega) hcur_pos hs_inv hres
      (bupd_join_u (bupd_u64 (c.sp0 + 120#64) key) (bupd_intro (ptsToUninit (c.sp0 + 128#64) 32))))
    dsimp only [ptsToU64]; sep_perm
  · prog_branch_false by exact Bool.eq_false_iff.mpr fun h => hhi (lsr32_bne_zero_iff.mp h)
    have hkey_lt : key.toNat < 2 ^ 32 := by omega
    prog_steps_block
    by_cases hwt_ge : 6 ≤ (key &&& 7#64).toNat
    · prog_branch_true by simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_true_eq]; omega
      have hres : PreKeyRecord.deserialize c.bs = .error .invalidProtobufEncoding := by
        have hwt_none : WireType.ofNat? (key.toNat % 8) = none := by
          rw [← key_and7_toNat]; exact wireType_ofNat_of_ge6 (by rw [BitVec.le_def]; exact hwt_ge)
        rw [← hloop_eq, decodeLoop_step_key_none _ hcur_ne (decodeKey_of_wt_none hdec hkey_lt hwt_none)]; rfl
      rw [hsplit_u48_8_8_32]; prog_steps_block; simp only [Val.encodeLE, Val.as64]
      rw [show (9223372036854775811#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 3 by decide +kernel]
      refine Entails.trans ?_ (pkr_key_err c 3 st s curBs.length restPtr rest (by omega) hcur_pos hs_inv hres
        (bupd_join_u (bupd_u64 (c.sp0 + 120#64) (key &&& 7#64)) (bupd_intro (ptsToUninit (c.sp0 + 128#64) 32))))
      dsimp only [ptsToU64]; sep_perm
    · prog_branch_false by simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_false_iff_not]; omega
      obtain ⟨wt, hwt_eq, hwt_bv⟩ := wireType_ofNat_of_lt6 (v := key &&& 7#64) (by rw [BitVec.lt_def]; show (key &&& 7#64).toNat < 6; omega)
      have hwt_mod : WireType.ofNat? (key.toNat % 8) = some wt := by rw [← key_and7_toNat]; exact hwt_eq
      have hwt_tr8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 wt.toNat))) = BitVec.ofNat 8 wt.toNat := by cases wt <;> rfl
      prog_steps_block
      let tag32 : BitVec 32 := (key.truncate 32) >>> 3
      have htag32_toNat : tag32.toNat = key.toNat / 8 := lsr_w_3_toNat hkey_lt
      by_cases ht0 : key.toNat / 8 < 1
      · prog_branch_true by rw [beq_iff_eq, bv32_eq_ofNat_iff tag32 0 (by omega)]; omega
        have hres : PreKeyRecord.deserialize c.bs = .error .invalidProtobufEncoding := by
          rw [← hloop_eq, decodeLoop_step_key_none _ hcur_ne (decodeKey_of_tag0 hdec hkey_lt hwt_mod ht0)]; rfl
        rw [hsplit_u48_8_40]; prog_steps_block; prog_steps_block; simp only [Val.encodeLE, Val.as64]
        rw [show (9223372036854775813#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 5 by decide +kernel]
        exact Entails.trans (by sep_perm) (pkr_key_err c 5 st s curBs.length restPtr rest (by omega) hcur_pos hs_inv hres
          (bupd_intro (ptsToUninit (c.sp0 + 120#64) 40)))
      · prog_branch_false by rw [beq_eq_false_iff_ne]; intro h; rw [bv32_eq_ofNat_iff tag32 0 (by omega)] at h; omega
        have hdk : decodeKey curBs = some ((tag32.toNat, wt), rest) :=
          decodeKey_of_valid hdec hkey_lt hwt_mod ht0 htag32_toNat
        have hstep := decodeLoop_step_key_some PreKeyRecordStructure.mergeField (st := st)
          (fun _ _ _ _ _ _ h => (pkr_mergeField_some_suffix h).1) hdk
        have hslice_sp : ptsTo c.slicePtr c.dqSlice c.bs =
            (ptsTo c.slicePtr c.dqSlice (c.bs.take (c.bs.length - rest.length)) ∗ ptsTo restPtr c.dqSlice rest) :=
          ptsTo_split_at_drop c.hs_bd hrest_le hrest_drop
        prog_steps_block
        by_cases ht3 : tag32.toNat = 3
        · prog_branch_true by rw [beq_iff_eq, bv32_eq_ofNat_iff tag32 3 (by omega)]; exact ht3
          rw [hwt_bv, hslice_sp]; prog_steps_block
          prog_ext_call! (pkrExt_bytesMerge c.B ⟨true, s, curBs.length, wt, c.sp0 + 72#64, c.sp0 + 104#64, c.sp0 + 32#64, restPtr, st.privateKey, rest, hrest_lt, hrest_cap, hs_inv⟩) => r0
          dsimp only [pkrBytesMergeAbi, pkrBytesMergeSpec, gprRegs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
          cases hm_eq : mergeBytes wt rest with
          | some p =>
            obtain ⟨valBs, nextBs⟩ := p; dsimp only
            obtain ⟨_, hnext_lt, hnext_drop_rest⟩ := mergeBytes_some_suffix hm_eq
            have hnext_le : nextBs.length ≤ rest.length := by omega
            have hnext_drop : nextBs = c.bs.drop (c.bs.length - nextBs.length) :=
              (drop_chain hrest_le hrest_drop hnext_le hnext_drop_rest).2
            refine unpack_ex1 fun s' ⟨hr0, hs'_inv, hOther⟩ => ?_
            subst hr0; prog_steps_block
            rw [cursor_chain_ptr c.slicePtr hbs_lt hrest_le hnext_le, ← hOther (c.sp0 + 48#64) st.publicKey]
            refine Entails.trans ?_ (hB3 { st with privateKey := valBs } s' nextBs hnext_le hnext_drop hs'_inv
              (by rw [← hloop_eq, hstep]; dsimp only [PreKeyRecordStructure.mergeField]; rw [ht3, hm_eq]; rfl))
            dsimp only [PkrCtx.loopInv]; rw [hslice_sp]; sep_perm
          | none =>
            dsimp only
            refine unpack_ex2 fun pa sa ⟨hpa, hsa⟩ => ?_
            sep_rw [prostDecodeErr0Own_peek_nz c.m.Block r0]
            refine Entails.trans (by sep_perm : _ ⊢ ⌜r0 ≠ 0#64⌝ ∗ _) (pure_sepConj_elim_left fun hr0_nz => ?_)
            prog_steps_block; prog_branch_false by exact beq_eq_false_iff_ne.mpr hr0_nz
            rw [hsplit_u48_8_40]; prog_steps_block; prog_steps_block; simp only [Val.encodeLE, Val.as64]
            have hres : PreKeyRecord.deserialize c.bs = .error .invalidProtobufEncoding := by
              rw [← hloop_eq, hstep]; dsimp only [PreKeyRecordStructure.mergeField]; rw [ht3, hm_eq]; rfl
            sep_rw [c.B.field1_to_own (c.sp0 + 48#64) s st.publicKey]
            refine Entails.trans ?_ (pkr_push44 c r0 (c.pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_126Atom.id)
              (c.pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_128Atom.id) 11#64 st pa sa hres hpa hsa)
            exact Entails.trans (by sep_perm) (bupd_rew1 (pkr_forget_cursor_err c.sp0) (by rw [hslice_sp]; sep_perm))
        · prog_branch_false by rw [beq_eq_false_iff_ne]; intro h; rw [bv32_eq_ofNat_iff tag32 3 (by omega)] at h; exact ht3 h
          prog_steps_block
          by_cases ht2 : tag32.toNat = 2
          · prog_branch_true by rw [beq_iff_eq, bv32_eq_ofNat_iff tag32 2 (by omega)]; exact ht2
            rw [hwt_bv, hslice_sp]; prog_steps_block
            prog_ext_call! (pkrExt_bytesMerge c.B ⟨false, s, curBs.length, wt, c.sp0 + 48#64, c.sp0 + 104#64, c.sp0 + 32#64, restPtr, st.publicKey, rest, hrest_lt, hrest_cap, hs_inv⟩) => r0
            dsimp only [pkrBytesMergeAbi, pkrBytesMergeSpec, gprRegs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
            cases hm_eq : mergeBytes wt rest with
            | some p =>
              obtain ⟨valBs, nextBs⟩ := p; dsimp only
              obtain ⟨_, hnext_lt, hnext_drop_rest⟩ := mergeBytes_some_suffix hm_eq
              have hnext_le : nextBs.length ≤ rest.length := by omega
              have hnext_drop : nextBs = c.bs.drop (c.bs.length - nextBs.length) :=
                (drop_chain hrest_le hrest_drop hnext_le hnext_drop_rest).2
              refine unpack_ex1 fun s' ⟨hr0, hs'_inv, hOther⟩ => ?_
              subst hr0; prog_steps_block
              rw [cursor_chain_ptr c.slicePtr hbs_lt hrest_le hnext_le, ← hOther (c.sp0 + 72#64) st.privateKey]
              refine Entails.trans ?_ (hB3 { st with publicKey := valBs } s' nextBs hnext_le hnext_drop hs'_inv
                (by rw [← hloop_eq, hstep]; dsimp only [PreKeyRecordStructure.mergeField]; rw [ht2, hm_eq]; rfl))
              dsimp only [PkrCtx.loopInv]; rw [hslice_sp]; sep_perm
            | none =>
              dsimp only
              refine unpack_ex2 fun pa sa ⟨hpa, hsa⟩ => ?_
              sep_rw [prostDecodeErr0Own_peek_nz c.m.Block r0]
              refine Entails.trans (by sep_perm : _ ⊢ ⌜r0 ≠ 0#64⌝ ∗ _) (pure_sepConj_elim_left fun hr0_nz => ?_)
              prog_steps_block; prog_branch_true by exact bne_iff_ne.mpr hr0_nz
              rw [hsplit_u48_8_40]; prog_steps_block; simp only [Val.encodeLE, Val.as64]
              have hres : PreKeyRecord.deserialize c.bs = .error .invalidProtobufEncoding := by
                rw [← hloop_eq, hstep]; dsimp only [PreKeyRecordStructure.mergeField]; rw [ht2, hm_eq]; rfl
              sep_rw [c.B.field2_to_own (c.sp0 + 72#64) s st.privateKey]
              refine Entails.trans ?_ (pkr_push44 c r0 (c.pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_126Atom.id)
                (c.pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_127Atom.id) 10#64 st pa sa hres hpa hsa)
              exact Entails.trans (by sep_perm) (bupd_rew1 (pkr_forget_cursor_err c.sp0) (by rw [hslice_sp]; sep_perm))
          · prog_branch_false by rw [beq_eq_false_iff_ne]; intro h; rw [bv32_eq_ofNat_iff tag32 2 (by omega)] at h; exact ht2 h
            prog_steps_block
            by_cases ht1 : tag32.toNat = 1
            · prog_branch_false by rw [bne_eq_false_iff_eq, bv32_eq_ofNat_iff tag32 1 (by omega)]; exact ht1
              rw [hwt_bv, hslice_sp]; prog_steps_block
              prog_ext_call! (pkrExt_int32Merge c.B ⟨s, curBs.length, wt, c.sp0 + 96#64, c.sp0 + 104#64, c.sp0 + 32#64, restPtr, st.id, rest, hrest_lt, hrest_cap, hs_inv⟩) => r0
              · dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; exact ⟨hwt_tr8, rfl, rfl, sp0_off_bd c.hsp0_208 (by omega)⟩
              dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
              have hmv_eq := mergeVarintField_eq_mergeUint32 wt rest
              cases hm_eq : mergeVarintField wt rest with
              | some p =>
                obtain ⟨val64, nextBs⟩ := p; dsimp only
                have hmu_eq : mergeUint32 wt rest = some (val64.truncate 32, nextBs) := by rw [← hmv_eq, hm_eq]; rfl
                obtain ⟨hnext_lt, hnext_drop_rest⟩ := mergeUint32_some_suffix hmu_eq
                have hnext_le : nextBs.length ≤ rest.length := by omega
                have hnext_drop : nextBs = c.bs.drop (c.bs.length - nextBs.length) :=
                  (drop_chain hrest_le hrest_drop hnext_le hnext_drop_rest).2
                refine Entails.trans (by sep_perm : _ ⊢ ⌜r0 = 0#64⌝ ∗ _) (pure_sepConj_elim_left fun hr0 => ?_)
                subst hr0; prog_steps_block
                rw [cursor_chain_ptr c.slicePtr hbs_lt hrest_le hnext_le]
                refine Entails.trans ?_ (hB3 { st with id := val64.truncate 32 } s nextBs hnext_le hnext_drop
                  (c.B.inv_shrink hs_inv (by omega))
                  (by rw [← hloop_eq, hstep]; dsimp only [PreKeyRecordStructure.mergeField]; rw [ht1, hmu_eq]; rfl))
                dsimp only [PkrCtx.loopInv]; rw [hslice_sp]; sep_perm
              | none =>
                dsimp only
                have hmu_eq : mergeUint32 wt rest = none := by rw [← hmv_eq, hm_eq]; rfl
                refine unpack_ex2 fun pa sa ⟨hpa, hsa⟩ => ?_
                sep_rw [prostDecodeErr0Own_peek_nz c.m.Block r0]
                refine Entails.trans (by sep_perm : _ ⊢ ⌜r0 ≠ 0#64⌝ ∗ _) (pure_sepConj_elim_left fun hr0_nz => ?_)
                prog_steps_block; prog_branch_false by exact beq_eq_false_iff_ne.mpr hr0_nz
                rw [hsplit_u48_8_40]; prog_steps_block; prog_steps_block; simp only [Val.encodeLE, Val.as64]
                have hres : PreKeyRecord.deserialize c.bs = .error .invalidProtobufEncoding := by
                  rw [← hloop_eq, hstep]; dsimp only [PreKeyRecordStructure.mergeField]; rw [ht1, hmu_eq]; rfl
                sep_rw [c.B.field1_to_own (c.sp0 + 48#64) s st.publicKey]
                sep_rw [c.B.field2_to_own (c.sp0 + 72#64) s st.privateKey]
                refine Entails.trans ?_ (pkr_push44 c r0 (c.pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_126Atom.id)
                  (c.pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_82Atom.id) 2#64 st pa sa hres hpa hsa)
                exact Entails.trans (by sep_perm) (bupd_rew1 (pkr_forget_cursor_err c.sp0) (by rw [hslice_sp]; sep_perm))
            · prog_branch_true by rw [bne_iff_ne]; intro h; rw [bv32_eq_ofNat_iff tag32 1 (by omega)] at h; exact ht1 h
              rw [hwt_bv, hslice_sp]; prog_steps_block
              prog_ext_call! (pkrExt_skipField c.B ⟨s, curBs.length, wt, tag32, c.sp0 + 104#64, c.sp0 + 32#64, restPtr, rest, hrest_lt, hrest_cap, hs_inv⟩) => r0
              · dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; exact ⟨hwt_tr8, trunc32_ze64 tag32, rfl, rfl⟩
              dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
              have hmf_skip : PreKeyRecordStructure.mergeField st tag32.toNat wt rest =
                  skipUnknown st tag32.toNat wt rest := by
                dsimp only [PreKeyRecordStructure.mergeField]; split <;> first | omega | rfl
              cases hs_eq : skipField (2 * rest.length + 2) 100 tag32.toNat wt rest with
              | some nextBs =>
                dsimp only
                obtain ⟨hnext_le, hnext_drop_rest⟩ := skipField_some_suffix _ _ _ _ _ _ hs_eq
                have hnext_drop : nextBs = c.bs.drop (c.bs.length - nextBs.length) :=
                  (drop_chain hrest_le hrest_drop hnext_le hnext_drop_rest).2
                refine Entails.trans (by sep_perm : _ ⊢ ⌜r0 = 0#64⌝ ∗ _) (pure_sepConj_elim_left fun hr0 => ?_)
                subst hr0; prog_steps_block
                rw [cursor_chain_ptr c.slicePtr hbs_lt hrest_le hnext_le]
                refine Entails.trans ?_ (hB3 st s nextBs hnext_le hnext_drop (c.B.inv_shrink hs_inv (by omega))
                  (by rw [← hloop_eq, hstep, hmf_skip]; dsimp only [skipUnknown, CryptoVerification.LibsignalProtoCodec.recursionLimit]; rw [hs_eq]; rfl))
                dsimp only [PkrCtx.loopInv]; rw [hslice_sp]; sep_perm
              | none =>
                dsimp only
                refine unpack_ex2 fun pa sa ⟨hpa, hsa⟩ => ?_
                sep_rw [prostDecodeErr0Own_peek_nz c.m.Block r0]
                refine Entails.trans (by sep_perm : _ ⊢ ⌜r0 ≠ 0#64⌝ ∗ _) (pure_sepConj_elim_left fun hr0_nz => ?_)
                prog_steps_block; prog_branch_false by exact beq_eq_false_iff_ne.mpr hr0_nz
                prog_steps_block
                have hres : PreKeyRecord.deserialize c.bs = .error .invalidProtobufEncoding := by
                  rw [← hloop_eq, hstep, hmf_skip]; dsimp only [skipUnknown, CryptoVerification.LibsignalProtoCodec.recursionLimit]; rw [hs_eq]; rfl
                sep_rw [c.B.field1_to_own (c.sp0 + 48#64) s st.publicKey]
                sep_rw [c.B.field2_to_own (c.sp0 + 72#64) s st.privateKey]
                sep_rw [prostDecodeErr0Own_to_box4 c.m.Block r0]
                refine Entails.trans ?_ (pkr_err33_bupd c r0 st pa sa hres (by omega) (by omega))
                refine Entails.trans (by sep_perm) (bupd_rew1 (pkr_forget_cursor_err c.sp0) ?_)
                rw [show ptsToUninit (c.sp0 + 100#64) 60 = (ptsToUninit (c.sp0 + 100#64) 12 ∗ ptsToUninit (c.sp0 + 112#64) 48) by
                  rw [show (60 : Nat) = 12 + 48 from rfl, ptsToUninit_add (addr := c.sp0 + 100#64) (m := 12) (n := 48) (by omega)]
                  simp [BitVec.add_assoc]]
                rw [hslice_sp]; sep_perm

private theorem bit7_sext64 (b : BitVec 8) :
    ((b.signExtend 64 &&& 9223372036854775808#64) != 0#64) = b.getLsbD 7 := by
  rw [← signExtend64_bit63]; bv_solve

private theorem bit7_sext32 (b : BitVec 8) :
    (((b.signExtend 32).zeroExtend 64 &&& 2147483648#64) != 0#64) = b.getLsbD 7 := by
  rw [← signExtend32_ze64_bit31]; bv_solve

private theorem pkr_loop_b8 (c : PkrCtx) (st : PreKeyRecordStructure) (s : c.B.State)
    (curBs : List (BitVec 8))
    (hcur_ne : curBs ≠ []) (hcur_le : curBs.length ≤ c.bs.length)
    (hcur_drop : curBs = c.bs.drop (c.bs.length - curBs.length))
    (hcond : ∃ hne : curBs ≠ [], 11 ≤ curBs.length ∨ (curBs.getLast hne).getLsbD 7 = false)
    (hs_inv : c.B.Inv s curBs.length)
    (hloop_eq : pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField curBs.length st curBs) =
      PreKeyRecord.deserialize c.bs)
    (hB12 : ∀ (key : BitVec 64) (rest : List (BitVec 8)),
      decodeVarint curBs = some (key, rest) → rest.length + 1 ≤ curBs.length →
      rest = c.bs.drop (c.bs.length - rest.length) →
      c.loopInv st s rest ⊢
        c.bc.wpBlk 12 [.int .w64 key, .int .w64 c.sretPtr, .int .w64 (c.sp0 + 48#64), .int .w64 (c.sp0 + 160#64)]) :
    c.loopState st s curBs ⊢
      c.bc.wpBlk 8 [.int .w64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - curBs.length)),
        .int .w64 c.sretPtr, .int .w64 (c.sp0 + 48#64), .int .w64 (c.sp0 + 160#64),
        .int .w64 (BitVec.ofNat 64 curBs.length), .int .w64 (c.sp0 + 40#64), .int .w64 (c.sp0 + 32#64)] := by
  dsimp only [PkrCtx.loopState]
  have hbs_lt : c.bs.length < 2 ^ 64 := by have := c.hbs_cap; unfold FILE_CAP at this; omega
  have hcur_pos : 1 ≤ curBs.length := List.length_pos_iff.mpr hcur_ne
  have hcur_cap : curBs.length ≤ FILE_CAP := le_trans hcur_le c.hbs_cap
  let curPtr := c.slicePtr + BitVec.ofNat 64 (c.bs.length - curBs.length)
  have hslice_sp : ptsTo c.slicePtr c.dqSlice c.bs =
      (ptsTo c.slicePtr c.dqSlice (c.bs.take (c.bs.length - curBs.length)) ∗ ptsTo curPtr c.dqSlice curBs) :=
    ptsTo_split_at_drop c.hs_bd hcur_le hcur_drop
  rw [hslice_sp, show ptsToUninit (c.sp0 + 112#64) 48 = (ptsToUninit (c.sp0 + 112#64) 24 ∗ ptsToUninit (c.sp0 + 136#64) 24) by
    rw [show (48 : Nat) = 24 + 24 from rfl, ptsToUninit_add (addr := c.sp0 + 112#64) (m := 24) (n := 24) (by omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  prog_steps_block
  prog_ext_call! (pkrExt_varintSlice c.B ⟨s, curBs.length, c.sp0 + 112#64, curPtr, curBs, hcur_pos, rfl, hcur_cap, hcond, hs_inv⟩) => _
  · dsimp only; exact ⟨rfl, rfl, rfl, sp0_off_bd c.hsp0_208 (by omega), c.curBd hcur_le⟩
  cases hdec : decodeVarint curBs with
  | some p =>
    obtain ⟨key, rest⟩ := p; dsimp only
    obtain ⟨k, hk_pos, hk_le, hrest_eq⟩ := decodeVarintAux_suffix curBs 0 0#64 key rest hdec
    have hrest_len : rest.length = curBs.length - k := by rw [hrest_eq, List.length_drop]
    have hrest_lt : rest.length + 1 ≤ curBs.length := by omega
    have hrest_le : rest.length ≤ curBs.length := by omega
    have hrest_drop : rest = c.bs.drop (c.bs.length - rest.length) :=
      (drop_chain hcur_le hcur_drop hrest_le (by rw [hrest_len, hrest_eq]; congr 1; omega)).2
    rw [pkr_u64_split32 (c.sp0 + 112#64) 0#64 0#32 (by decide +kernel)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block; prog_steps_block
    prog_branch_false by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : curBs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : curBs.length - rest.length < 2 ^ 64), decide_eq_false_iff_not]; omega
    prog_steps_block; prog_enter
    have hforget48 : (ptsToU32 (c.sp0 + 112#64) .full 0#32 ∗ ptsToU32 (c.sp0 + 116#64) .full 0#32 ∗
        ptsToU64 (c.sp0 + 120#64) .full key ∗ ptsToU64 (c.sp0 + 128#64) .full (BitVec.ofNat 64 (curBs.length - rest.length)) ∗
        ptsToUninit (c.sp0 + 136#64) 24) ⊢ |==> ptsToUninit (c.sp0 + 112#64) 48 :=
      bupd_join_u (bupd_u32 (c.sp0 + 112#64) 0#32) (bupd_join_u (bupd_u32 (c.sp0 + 116#64) 0#32)
        (bupd_join_u (bupd_u64 (c.sp0 + 120#64) key) (bupd_join_u (bupd_u64 (c.sp0 + 128#64) _) (bupd_intro _))))
    refine Entails.trans (by sep_perm) (bupd_rw_sep hforget48 ?_)
    prog_steps_block; simp only [Val.encodeLE, Val.as64]
    rw [cursor_chain_ptr c.slicePtr hbs_lt hcur_le hrest_le,
      show BitVec.ofNat 64 curBs.length - BitVec.ofNat 64 (curBs.length - rest.length) = BitVec.ofNat 64 rest.length by
        rw [bv64_ofNat_sub (by omega) (by omega), Nat.sub_sub_self hrest_le]]
    refine Entails.trans ?_ (hB12 key rest hdec hrest_lt hrest_drop)
    dsimp only [PkrCtx.loopInv]; rw [hslice_sp]; sep_rw [c.curPack (curBs := rest) (by omega)]; sep_perm
  | none =>
    dsimp only
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun boxPtr => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun pad8 => ?_
    refine unpack_ex2 fun pa sa ⟨hpad8, hpa, hsa⟩ => ?_
    rw [pkr_u64_split32 (c.sp0 + 112#64) 1#64 1#32 (by decide +kernel)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block; prog_steps_block
    have hres : PreKeyRecord.deserialize c.bs = .error .invalidProtobufEncoding := by
      have hdk : decodeKey curBs = none := by dsimp only [decodeKey]; rw [hdec]
      rw [← hloop_eq, decodeLoop_step_key_none _ hcur_ne hdk]; rfl
    sep_rw [c.B.field1_to_own (c.sp0 + 48#64) s st.publicKey]
    sep_rw [c.B.field2_to_own (c.sp0 + 72#64) s st.privateKey]
    sep_rw [prostDecodeErr0Own_to_box4 c.m.Block boxPtr]
    have h48 : (ptsToUninit c.sp0 32 ∗ ptsToU64 (c.sp0 + 32#64) .full curPtr ∗
        ptsToU64 (c.sp0 + 40#64) .full (BitVec.ofNat 64 curBs.length)) ⊢ |==> ptsToUninit c.sp0 48 :=
      bupd_join_u (bupd_intro (ptsToUninit c.sp0 32))
        (bupd_join_u (bupd_u64 (c.sp0 + 32#64) curPtr) (bupd_u64 (c.sp0 + 40#64) _))
    have h60 : (ptsToUninit (c.sp0 + 100#64) 4 ∗ ptsToU64 (c.sp0 + 104#64) .full (c.sp0 + 32#64) ∗
        ptsToU32 (c.sp0 + 112#64) .full 1#32 ∗ ptsToU32 (c.sp0 + 116#64) .full 0#32 ∗
        ptsToU64 (c.sp0 + 120#64) .full boxPtr ∗ ptsTo (c.sp0 + 128#64) .full pad8 ∗
        ptsToUninit (c.sp0 + 136#64) 24) ⊢ |==> ptsToUninit (c.sp0 + 100#64) 60 :=
      bupd_join_u (bupd_intro (ptsToUninit (c.sp0 + 100#64) 4)) (bupd_join_u (bupd_u64 (c.sp0 + 104#64) _)
        (bupd_join_u (bupd_u32 (c.sp0 + 112#64) 1#32) (bupd_join_u (bupd_u32 (c.sp0 + 116#64) 0#32)
        (bupd_join_u (bupd_u64 (c.sp0 + 120#64) boxPtr) (bupd_join_u (bupd_u (a := c.sp0 + 128#64) hpad8) (bupd_intro _))))))
    refine Entails.trans ?_ (pkr_err33_bupd c boxPtr st pa sa hres hpa hsa)
    exact Entails.trans (by sep_perm) (bupd_rew2 h48 h60 (by rw [hslice_sp]; sep_perm))

private theorem pkr_loop_b4 (c : PkrCtx) :
    ∀ (n : Nat) (st : PreKeyRecordStructure) (s : c.B.State) (curBs : List (BitVec 8)),
      curBs.length = n → curBs ≠ [] → curBs.length ≤ c.bs.length →
      curBs = c.bs.drop (c.bs.length - curBs.length) → c.B.Inv s curBs.length →
      pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField curBs.length st curBs) =
        PreKeyRecord.deserialize c.bs →
      c.loopState st s curBs ⊢
        c.bc.wpBlk 4 [.int .w64 c.sretPtr, .int .w64 (c.sp0 + 48#64), .int .w64 (c.sp0 + 160#64),
          .int .w64 (BitVec.ofNat 64 curBs.length), .int .w64 (c.sp0 + 40#64), .int .w64 (c.sp0 + 32#64)] := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro st s curBs hn hcur_ne hcur_le hcur_drop hs_inv hloop_eq
    dsimp only [PkrCtx.loopState]
    have hbs_lt : c.bs.length < 2 ^ 64 := by have := c.hbs_cap; unfold FILE_CAP at this; omega
    have hcur_pos : 1 ≤ curBs.length := List.length_pos_iff.mpr hcur_ne
    have hcur_cap : curBs.length ≤ FILE_CAP := le_trans hcur_le c.hbs_cap
    have hB12 : ∀ (key : BitVec 64) (rest : List (BitVec 8)),
        decodeVarint curBs = some (key, rest) → rest.length + 1 ≤ curBs.length →
        rest = c.bs.drop (c.bs.length - rest.length) →
        c.loopInv st s rest ⊢
          c.bc.wpBlk 12 [.int .w64 key, .int .w64 c.sretPtr, .int .w64 (c.sp0 + 48#64), .int .w64 (c.sp0 + 160#64)] :=
      fun key rest hdec hrest_lt hrest_drop =>
        pkr_loop_b12 c st s curBs rest key hcur_ne hcur_le hdec hrest_lt hrest_drop hs_inv hloop_eq
          fun st' s' nextBs hnext_le hnext_drop hs'_inv hloop' =>
            pkr_loop_b3 c st' s' nextBs (by omega) hs'_inv hloop' fun hne' =>
              ih nextBs.length (by omega) st' s' nextBs rfl hne' (by omega) hnext_drop hs'_inv hloop'
    cases hcons : curBs with
    | nil => exact (hcur_ne hcons).elim
    | cons b0 rest0 =>
      subst hcons
      let curPtr := c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)
      have hlen_r0 : rest0.length + 1 = (b0 :: rest0).length := rfl
      have hslice_sp : ptsTo c.slicePtr c.dqSlice c.bs =
          (ptsTo c.slicePtr c.dqSlice (c.bs.take (c.bs.length - (b0 :: rest0).length)) ∗
           ptsTo curPtr c.dqSlice [b0] ∗ ptsTo (curPtr + 1#64) c.dqSlice rest0) := by
        rw [ptsTo_split_at_drop c.hs_bd hcur_le hcur_drop,
          show (b0 :: rest0) = [b0] ++ rest0 from rfl,
          ptsTo_append (by simp; omega)]
        rfl
      rw [hslice_sp]
      prog_steps_block
      by_cases hb7 : b0.getLsbD 7 = false
      · prog_branch_false by rw [bit7_sext64, hb7]
        prog_steps_block; prog_steps_block; simp only [Val.encodeLE, Val.as64]
        have hrest_le : rest0.length ≤ (b0 :: rest0).length := by simp
        have hrest_drop : rest0 = c.bs.drop (c.bs.length - rest0.length) :=
          (drop_chain hcur_le hcur_drop hrest_le (by simp)).2
        have hptr_eq : curPtr + 1#64 = c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest0.length) := by
          have := cursor_chain_ptr c.slicePtr hbs_lt hcur_le hrest_le
          rwa [show (b0 :: rest0).length - rest0.length = 1 by omega] at this
        rw [hptr_eq, show BitVec.ofNat 64 (b0 :: rest0).length - 1#64 = BitVec.ofNat 64 rest0.length by
          simpa using bv64_ofNat_sub (n := (b0 :: rest0).length) (k := 1) (by simp) (by omega)]
        refine Entails.trans ?_ (hB12 (b0.signExtend 64) rest0 (decodeVarint_cons_bit7_false hb7) (by simp) hrest_drop)
        dsimp only [PkrCtx.loopInv]; rw [hslice_sp, hptr_eq]; sep_rw [c.curPack (curBs := rest0) (by omega)]; sep_perm
      · prog_branch_true by rw [bit7_sext64, Bool.eq_true_of_not_eq_false hb7]
        prog_steps_block
        by_cases hgt10 : 11 ≤ (b0 :: rest0).length
        · prog_branch_true by
            simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
            rw [Nat.mod_eq_of_lt (by omega : 10 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : (b0 :: rest0).length < 2 ^ 64)]; omega
          refine Entails.trans ?_ (pkr_loop_b8 c st s (b0 :: rest0) hcur_ne hcur_le hcur_drop
            ⟨hcur_ne, Or.inl hgt10⟩ hs_inv hloop_eq hB12)
          dsimp only [PkrCtx.loopState]; rw [hslice_sp]; sep_perm
        · prog_branch_false by
            simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
            rw [Nat.mod_eq_of_lt (by omega : 10 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : (b0 :: rest0).length < 2 ^ 64)]; omega
          have hcur_bd : curPtr.toNat + (b0 :: rest0).length ≤ 2 ^ 64 := c.curBd hcur_le
          obtain ⟨pLast, hpLast, hlast_sp⟩ := ptsTo_split_last_at_m1 curPtr c.dqSlice (b0 :: rest0) hcur_ne (by omega) hcur_bd
          have hslice_last : (ptsTo c.slicePtr c.dqSlice (c.bs.take (c.bs.length - (b0 :: rest0).length)) ∗
              ptsTo curPtr c.dqSlice [b0] ∗ ptsTo (curPtr + 1#64) c.dqSlice rest0) =
              (ptsTo c.slicePtr c.dqSlice (c.bs.take (c.bs.length - (b0 :: rest0).length)) ∗
               ptsTo curPtr c.dqSlice (b0 :: rest0).dropLast ∗ ptsTo pLast c.dqSlice [(b0 :: rest0).getLast hcur_ne]) := by
            rw [← hslice_sp, ptsTo_split_at_drop c.hs_bd hcur_le hcur_drop, hlast_sp]
          have hpLast' : curPtr + BitVec.ofNat 64 (b0 :: rest0).length + (-1#64) = pLast := by
            rw [← hpLast]; bv_solve
          sep_rw [show (ptsTo c.slicePtr c.dqSlice (c.bs.take (c.bs.length - (b0 :: rest0).length)) ∗
              ptsTo curPtr c.dqSlice [b0] ∗ ptsTo (curPtr + 1#64) c.dqSlice rest0) = _ from hslice_last]
          prog_enter; rw [← hpLast']; prog_steps_block
          by_cases hlast7 : ((b0 :: rest0).getLast hcur_ne).getLsbD 7 = false
          · prog_branch_false by rw [bit7_sext32, hlast7]
            refine Entails.trans ?_ (pkr_loop_b8 c st s (b0 :: rest0) hcur_ne hcur_le hcur_drop
              ⟨hcur_ne, Or.inr hlast7⟩ hs_inv hloop_eq hB12)
            dsimp only [PkrCtx.loopState]; rw [hslice_sp, hslice_last, ← hpLast']; sep_perm
          · prog_branch_true by rw [bit7_sext32, Bool.eq_true_of_not_eq_false hlast7]
            have hcur_re : (ptsTo curPtr c.dqSlice (b0 :: rest0).dropLast ∗ ptsTo (curPtr + BitVec.ofNat 64 (b0 :: rest0).length + (-1#64)) c.dqSlice [(b0 :: rest0).getLast hcur_ne]) =
                ptsTo curPtr c.dqSlice (b0 :: rest0) := by rw [hpLast', ← hlast_sp]
            sep_rw [hcur_re]
            prog_steps_block
            have hsr_in : (ptsToU64 (c.sp0 + 32#64) .full curPtr ∗ ptsToU64 (c.sp0 + 40#64) .full (BitVec.ofNat 64 (b0 :: rest0).length)) =
                SliceRefOwn (c.sp0 + 32#64) curPtr (b0 :: rest0).length := by
              dsimp only [SliceRefOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
            sep_rw [hsr_in]
            prog_ext_call! (pkrExt_varintSlow c.B ⟨s, (b0 :: rest0).length, c.sp0 + 104#64, c.sp0 + 32#64, curPtr, b0 :: rest0, hcur_pos, rfl, hcur_cap, hs_inv⟩) => (r0, r1)
            dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
            cases hvs : varintSlow (b0 :: rest0) with
            | some p =>
              obtain ⟨key, consumed⟩ := p; dsimp only
              obtain ⟨hcons_pos, hcons_le, hdec⟩ := (varintSlow_some_iff (b0 :: rest0) key consumed).mp hvs
              let rest := (b0 :: rest0).drop consumed
              have hrest_len : rest.length = (b0 :: rest0).length - consumed := List.length_drop
              have hrest_lt : rest.length + 1 ≤ (b0 :: rest0).length := by omega
              have hrest_le : rest.length ≤ (b0 :: rest0).length := by omega
              have hrest_drop : rest = c.bs.drop (c.bs.length - rest.length) :=
                (drop_chain hcur_le hcur_drop hrest_le (by rw [hrest_len]; dsimp only [rest]; congr 1; omega)).2
              refine Entails.trans (by sep_perm : _ ⊢ ⌜r0 = 0#64 ∧ r1 = key⌝ ∗ _) (pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_)
              subst hr0; subst r1
              prog_steps_block
              have hptr_eq : curPtr + BitVec.ofNat 64 consumed =
                  c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length) := by
                have := cursor_chain_ptr c.slicePtr hbs_lt hcur_le hrest_le
                rwa [show (b0 :: rest0).length - rest.length = consumed by omega] at this
              dsimp only [SliceRefOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
              rw [hptr_eq, ← hrest_len]
              refine Entails.trans ?_ (hB12 key rest hdec hrest_lt hrest_drop)
              dsimp only [PkrCtx.loopInv]; rw [ptsTo_split_at_drop c.hs_bd hcur_le hcur_drop]
              sep_rw [c.curPack (curBs := rest) (by omega)]; sep_perm
            | none =>
              dsimp only
              rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun padBs => ?_
              refine unpack_ex2 fun pa sa ⟨hr0, hpadBs, hpa, hsa⟩ => ?_
              subst hr0
              prog_steps_block; prog_steps_block
              have hres : PreKeyRecord.deserialize c.bs = .error .invalidProtobufEncoding := by
                have hdk : decodeKey (b0 :: rest0) = none := by dsimp only [decodeKey]; rw [decodeVarint_none_of_varintSlow_none hvs]
                rw [← hloop_eq, decodeLoop_step_key_none _ hcur_ne hdk]; rfl
              sep_rw [c.B.field1_to_own (c.sp0 + 48#64) s st.publicKey]
              sep_rw [c.B.field2_to_own (c.sp0 + 72#64) s st.privateKey]
              sep_rw [prostDecodeErrInner_to_box4 c.m.Block r1 (c := 0) []
                (prostKindNonOwning_of_word padBs hpadBs (k := 1) (by omega) rfl) (by decide +kernel)]
              dsimp only [SliceRefOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
              have h48 : (ptsToUninit c.sp0 32 ∗
                  ptsToU64 (c.sp0 + 32#64) .full (curPtr + BitVec.ofNat 64 (min 10 (b0 :: rest0).length)) ∗
                  ptsToU64 (c.sp0 + 40#64) .full (BitVec.ofNat 64 ((b0 :: rest0).length - min 10 (b0 :: rest0).length))) ⊢
                  |==> ptsToUninit c.sp0 48 :=
                bupd_join_u (bupd_intro (ptsToUninit c.sp0 32))
                  (bupd_join_u (bupd_u64 (c.sp0 + 32#64) _) (bupd_u64 (c.sp0 + 40#64) _))
              have h60 : (ptsToUninit (c.sp0 + 100#64) 4 ∗ ptsToU64 (c.sp0 + 104#64) .full (c.sp0 + 32#64) ∗
                  ptsToUninit (c.sp0 + 112#64) 48) ⊢ |==> ptsToUninit (c.sp0 + 100#64) 60 :=
                bupd_join_u (bupd_intro (ptsToUninit (c.sp0 + 100#64) 4))
                  (bupd_join_u (bupd_u64 (c.sp0 + 104#64) _) (bupd_intro _))
              refine Entails.trans ?_ (pkr_err33_bupd c r1 st pa sa hres hpa hsa)
              exact Entails.trans (by sep_perm) (bupd_rew2 h48 h60 (by rw [ptsTo_split_at_drop c.hs_bd hcur_le hcur_drop]; sep_perm))

theorem pre_key_record_deserialize_gen_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {dqSlice : Dfrac}
    {physAvail slotsAvail physNeed slotsNeed stackNeed : Nat}
    (B : PkrLoopBackend ctx m dqSlice (physAvail - physNeed) (slotsAvail - slotsNeed) stackNeed)
    (sretPtr slicePtr : BitVec 64) (bs : List (BitVec 8))
    (hst : 208 + prostDecodeSubStack m ≤ stackNeed)
    (hinit : ∀ (sp0 : BitVec 64),
      sp0.toNat + 208 ≤ 2 ^ 64 → physNeed ≤ physAvail → slotsNeed ≤ slotsAvail → bs.length ≤ FILE_CAP →
      (ptsToU64 (sp0 + 48#64) .full 0#64 ∗ ptsToU64 (sp0 + 56#64) .full 1#64 ∗ ptsToU64 (sp0 + 64#64) .full 0#64 ∗
       ptsToU64 (sp0 + 72#64) .full 0#64 ∗ ptsToU64 (sp0 + 80#64) .full 1#64 ∗ ptsToU64 (sp0 + 88#64) .full 0#64 ∗
       m.Heap physAvail slotsAvail) ⊢
      ∃ₛ s0 : B.State, ⌜B.Inv s0 bs.length⌝ ∗ B.Field1Own (sp0 + 48#64) s0 [] ∗ B.Field2Own (sp0 + 72#64) s0 [] ∗ B.Heap s0)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr preKeyRecordDeserializeAtom.id) ctx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  by_cases hstMax : stackNeed ≤ 0xfffffffffffffff0
  swap
  · rw [AbiCallOk.def_iff]
    intro rb cap hsp hcap
    have hsp_le : rb.sp.toNat ≤ 0xfffffffffffffff0 := by have := rb.sp.isLt; omega
    dsimp only [preKeyRecordDeserializeSpec] at hcap
    refine AtomSep.Reaches.mono_pre (P' := ⌜False⌝) ?_ (AtomSep.Reaches.false_left _ _ _)
    unfold AtomSep.StackBelow
    refine Entails.trans (by sep_perm : _ ⊢ ⌜cap ≤ rb.sp.toNat⌝ ∗ _) ?_
    exact pure_sepConj_elim_left fun hle => (by omega : False).elim
  have hro3e0 : ctx ⊢ RODataAtomLoaded cst16_off3e0Atom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  have h3e0_pts : ctx ⊢ ptsTo (pl.atomAddr cst16_off3e0Atom.id) .discarded cst16_off3e0Atom.bytes :=
    Entails.trans hro3e0 (roDataAtomLoaded_noRelocs rfl)
  have hLinked := pkrProgLinked B hst hpl halloc hcodecs hrt hm hwire
  let physMin := physAvail - physNeed
  let slotsMin := slotsAvail - slotsNeed
  let roPts := ptsTo (pl.atomAddr cst16_off3e0Atom.id) .discarded cst16_off3e0Atom.bytes
  let baseSpec := preKeyRecordDeserializeSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed
  refine abiCallOk_of_wpProgCall_sret_first (sym := 15) (ccId := 0) (nArgs := 2) (tp := 0#64)
    hLinked (by simp [pkrExt]; rfl) (by change 208 + (stackNeed - 208) ≤ stackNeed; omega)
    (fun sret xs => baseSpec.pre { x8 := sret, x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64 })
    (fun sret xs => baseSpec.post { x8 := sret, x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64 } {})
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sretVal xs hLen
  match xs, hLen with
  | [ptrVal, lenVal], _ =>
    dsimp only [baseSpec, preKeyRecordDeserializeSpec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    refine Entails.trans (sepConj_mono h3e0_pts Entails.rfl) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜sretVal = sretPtr ∧ ptrVal = slicePtr ∧ lenVal = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length ≤ FILE_CAP ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hsret56, hs_bd, hbs_cap, hpa_need, hsa_need⟩ => ?_
    subst sretVal ptrVal lenVal
    prog_inline
    intro ab hab
    have hsp0_208 : (ab 0).toNat + 208 ≤ 2 ^ 64 := ab0_bound_208 (by omega) hab
    have hsp0_160 : (ab 0).toNat + 160 ≤ 2 ^ 64 := by omega
    let sp0 := ab 0
    let c : PkrCtx :=
      { onExit, pl, ctx, hPers := inferInstance, m, dqSlice,
        physAvail, slotsAvail, physNeed, slotsNeed, stackNeed,
        B, sretPtr, slicePtr, bs, ab, hsp0_208, hsret56, hs_bd, hbs_cap }
    prog_alloca_split (ab 0) into [16, 16, 8, 8, 16, 16, 16, 4, 4, 8, 48]
    prog_steps_block
    have h48_sp := ptsTo_w128_pair (sp0 + 48#64) 18446744073709551616#128 0#64 1#64 (by decide +kernel)
    have h64_sp := ptsTo_w128_pair (sp0 + 64#64) 0#128 0#64 0#64 (by decide +kernel)
    have h80_sp := ptsTo_w128_pair (sp0 + 80#64) 1#128 1#64 0#64 (by decide +kernel)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h48_sp h64_sp h80_sp
    by_cases hempty : bs = []
    · subst hempty
      prog_branch_true by rfl
      have hres : PreKeyRecord.deserialize [] = .ok ⟨{ id := 0#32, publicKey := [], privateKey := [] }⟩ := rfl
      rw [h80_sp]
      prog_enter; prog_materialize (sp0 + 100#64); intro pad4 hpad4
      simp only [Val.encodeLE, Val.as64, Val.asInt]
      sep_rw [pkr_pack_88_16 sp0 0#64 0#32 pad4 hpad4]
      prog_steps_block
      rw [encodeLE_decodeLE_16 (by simp [hpad4])]
      have hjoin : (ptsToU64 (sp0 + 32#64) .full slicePtr ∗ ptsToU64 (sp0 + 40#64) .full 0#64 ∗
          ptsTo (sp0 + 48#64) .full (leBytes128 18446744073709551616#128) ∗
          ptsTo (sp0 + 64#64) .full (leBytes128 0#128) ∗ ptsToU64 (sp0 + 80#64) .full 1#64 ∗
          ptsTo (sp0 + 88#64) .full (leBytes64 0#64 ++ leBytes32 0#32 ++ pad4) ∗
          ptsToU64 (sp0 + 104#64) .full (sp0 + 32#64) ∗ ptsToUninit (sp0 + 112#64) 48) ⊢
          |==> ptsToUninit (sp0 + 32#64) 128 :=
        bupd_join_u (bupd_u64 (sp0 + 32#64) slicePtr) (bupd_join_u (bupd_u64 (sp0 + 40#64) 0#64)
          (bupd_join_u (bupd_u (a := sp0 + 48#64) (n := 16) (by simp))
          (bupd_join_u (bupd_u (a := sp0 + 64#64) (n := 16) (by simp))
          (bupd_join_u (bupd_u64 (sp0 + 80#64) 1#64)
          (bupd_join_u (bupd_u (a := sp0 + 88#64) (n := 16) (by simp [hpad4]))
          (bupd_join_u (bupd_u64 (sp0 + 104#64) _) (bupd_intro _)))))))
      have hok := pkr_ok27 c { id := 0#32, publicKey := [], privateKey := [] } 0 0 1#64 1#64 pad4
        physAvail slotsAvail hres (Nat.sub_le _ _) (Nat.sub_le _ _) hpad4
        ⟨by simp, by omega, by decide +kernel, by decide +kernel⟩
        ⟨by simp, by omega, by decide +kernel, by decide +kernel⟩
      rw [show (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 ([] : List (BitVec 8)).length) ++
          leBytes64 (BitVec.ofNat 64 0)) 0) = 0#128 by decide +kernel] at hok
      refine Entails.trans ?_ hok
      exact Entails.trans (by sep_perm) (bupd_rew1 hjoin (by dsimp only [c, PkrCtx.sp0, PkrCtx.roPts]; simp only [↓reduceIte]; sep_cancel))
    · prog_branch_false by
        have hpos : bs.length ≠ 0 := fun h => hempty (List.eq_nil_of_length_eq_zero h)
        have hlt : bs.length < 2 ^ 64 := by unfold FILE_CAP at hbs_cap; omega
        exact Bool.eq_false_iff.mpr fun h => hpos ((ofNat64_eq_zero_iff hlt).mp h)
      prog_steps_block
      rw [h48_sp, h64_sp, h80_sp]
      simp only [Val.encodeLE, Val.as64, Val.asInt]
      sep_rw [(ptsToUninit_add (addr := sp0) (m := 16) (n := 16) (by omega)).symm]
      sep_rw [hinit sp0 hsp0_208 hpa_need hsa_need hbs_cap]
      refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ s0 : B.State, ⌜B.Inv s0 bs.length⌝ ∗
          B.Field1Own (sp0 + 48#64) s0 [] ∗ B.Field2Own (sp0 + 72#64) s0 [] ∗ B.Heap s0) ∗ _)
        (unpack_ex1 fun s0 hs0_inv => ?_)
      refine Entails.trans ?_ (pkr_loop_b4 c bs.length { id := 0#32, publicKey := [], privateKey := [] } s0 bs rfl hempty
        (Nat.le_refl _) (by dsimp only [c]; simp) hs0_inv rfl)
      dsimp only [c, PkrCtx.loopState, PkrCtx.sp0, PkrCtx.roPts]
      rw [Nat.sub_self, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      sep_cancel




/-! ## 3. `MallocngIface` Backend & Top-Level `AbiCallOk` Theorems -/

private theorem entails_pull_exists {α : Type} {P Q : SepProp} {Φ : α → SepProp}
    (h : ∀ a, P ∗ Φ a ⊢ Q) : P ∗ (∃ₛ a, Φ a) ⊢ Q := by
  rw [AtomSep.sepConj_comm, AtomSep.sepExists_sepConj_left]
  exact sepExists_elim fun a => Entails.trans (by rw [AtomSep.sepConj_comm]; exact Entails.rfl) (h a)

private theorem pack_ex_budget {Q : Nat → Nat → SepProp} {pa sa paLo saLo : Nat}
    (hpa : paLo ≤ pa) (hsa : saLo ≤ sa) :
    Q pa sa ⊢ ∃ₛ pa' sa' : Nat, ⌜paLo ≤ pa' ∧ saLo ≤ sa'⌝ ∗ Q pa' sa' := by
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl

private theorem mallocng_bytes_merge {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (dqSlice : Dfrac) (physMin slotsMin stackCap : Nat)
    (hst : 208 + prostDecodeSubStack m ≤ stackCap) (hprost : ProtocolProstPrimitives onExit pl ctx m)
    (s : Nat × Nat) (curLen : Nat) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr restPtr : BitVec 64) (oldBs rest : List (BitVec 8))
    (hrest_lt : rest.length + 1 ≤ curLen) (hrest_cap : rest.length ≤ FILE_CAP)
    (hs_inv : physMin + prostLoopPhys curLen ≤ s.1 ∧ slotsMin + prostLoopSlots curLen ≤ s.2) :
    AbiCallOk onExit (pl.atomAddr CodecsProstSpecs.prostBytesMergeVecAtom.id) ctx
      (pkrBytesMergeSpec m.Heap m.Block (fun p _ bs => RustVecU8Own m.Block p .full bs)
        (fun p _ bs => RustVecU8Own m.Block p .full bs) (fun st => m.Heap st.1 st.2)
        (fun st n => physMin + prostLoopPhys n ≤ st.1 ∧ slotsMin + prostLoopSlots n ≤ st.2)
        (stackCap - 208) physMin slotsMin wt vecPtr bufPtrPtr slicePtr restPtr dqSlice oldBs rest s) := by
  obtain ⟨hsp_le, hmax_le⟩ := prostBytesMergeStepPhys_le (by unfold FILE_CAP at hrest_cap; omega)
  have hst_bm : 224 + CodecsProstSpecs.prostBytesMergeSubStack m ≤ stackCap - 208 := by
    have hb := (prostDecodeSubStack_bounds m).2.2.1; omega
  refine AbiCallOk.conseq hst_bm
    (fun _ => by
      dsimp only [pkrBytesMergeSpec, prostBytesMergeVecSpec]
      apply pure_sepConj_elim_left; rintro ⟨h0, h1, h2⟩
      exact pure_sepConj_intro_left ⟨h0, h1, h2, by unfold FILE_CAP at hrest_cap; omega, hmax_le,
        by unfold prostLoopPhys at hs_inv; omega, by unfold prostLoopSlots at hs_inv; omega⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [pkrBytesMergeSpec, prostBytesMergeVecSpec]
      cases hm_eq : mergeBytes wt rest with
      | some p =>
        obtain ⟨valBs, nextBs⟩ := p; dsimp only
        obtain ⟨_, hnext_lt, _⟩ := mergeBytes_some_suffix hm_eq
        refine sepExists_elim fun pa => sepExists_elim fun sa => pure_sepConj_elim_left fun ⟨hx0, hpa, hsa⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ (pa, sa))
        exact pure_sepConj_intro_left ⟨hx0, ⟨by unfold prostLoopPhys at hs_inv ⊢; omega,
          by unfold prostLoopSlots at hs_inv ⊢; omega⟩, fun _ _ => rfl⟩ Entails.rfl
      | none =>
        dsimp only
        refine sepExists_elim fun pa => sepExists_elim fun sa => pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
        refine pure_sepConj_intro_left ⟨?_, ?_⟩ Entails.rfl <;> (unfold prostLoopPhys prostLoopSlots at hs_inv; omega))
    (hprost.bytes_merge_vec_ok wt vecPtr bufPtrPtr slicePtr restPtr dqSlice oldBs rest s.1 s.2)

private noncomputable def pkrMallocngBackend {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (dqSlice : Dfrac) (physMin slotsMin stackCap : Nat)
    (hst : 208 + prostDecodeSubStack m ≤ stackCap)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    PkrLoopBackend ctx m dqSlice physMin slotsMin stackCap where
  State := Nat × Nat
  Inv := fun s n => physMin + prostLoopPhys n ≤ s.1 ∧ slotsMin + prostLoopSlots n ≤ s.2
  inv_shrink := fun hs hle => by unfold prostLoopPhys prostLoopSlots at hs ⊢; exact ⟨by omega, by omega⟩
  Heap := fun s => m.Heap s.1 s.2
  Field1Own := fun p _ bs => RustVecU8Own m.Block p .full bs
  Field2Own := fun p _ bs => RustVecU8Own m.Block p .full bs
  field1_to_own := fun _ _ _ => Entails.rfl
  field2_to_own := fun _ _ _ => Entails.rfl
  exit_ok_heap := fun s hs => by
    refine pack_ex_budget ?_ ?_ <;> (unfold prostLoopPhys prostLoopSlots at hs; omega)
  exit_err_heap := fun s _ _ hs => by
    refine pack_ex_budget ?_ ?_ <;> (unfold prostLoopPhys prostLoopSlots at hs; omega)
  bytes_merge_1 := mallocng_bytes_merge m dqSlice physMin slotsMin stackCap hst hprost
  bytes_merge_2 := mallocng_bytes_merge m dqSlice physMin slotsMin stackCap hst hprost
  int32_merge := fun s _ wt valPtr bufPtrPtr slicePtr restPtr oldVal rest _ hcap hinv => by
    have hc72 := prostCost72_bounds
    refine AbiCallOk.conseq (by dsimp only [pkrInt32MergeSpec, prostInt32MergeSpec]; have hb := (prostDecodeSubStack_bounds m).2.1; omega)
      (fun _ => by
        dsimp only [pkrInt32MergeSpec, prostInt32MergeSpec]; apply pure_sepConj_elim_left; rintro ⟨h0, h1, h2, h3⟩
        exact pure_sepConj_intro_left ⟨h0, h1, h2, h3, by unfold FILE_CAP at hcap; omega,
          by unfold prostLoopPhys at hinv; omega, by unfold prostLoopSlots at hinv; omega⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [pkrInt32MergeSpec, prostInt32MergeSpec]
        cases mergeVarintField wt rest with
        | some p => obtain ⟨_, _⟩ := p; exact Entails.rfl
        | none =>
          dsimp only
          refine Entails.trans ?_ (sepExists_intro _ (s.1 - mallocPhysCost 72))
          refine Entails.trans ?_ (sepExists_intro _ (s.2 - mallocSlotsCost 72))
          refine pure_sepConj_intro_left ⟨?_, ?_⟩ Entails.rfl <;> (unfold prostLoopPhys prostLoopSlots at hinv; omega))
      (hprost.int32_merge_ok wt valPtr bufPtrPtr slicePtr restPtr dqSlice oldVal rest s.1 s.2)
  skip_field := fun s _ wt tag32 bufPtrPtr slicePtr restPtr rest _ hcap hinv => by
    have hc72 := prostCost72_bounds
    refine AbiCallOk.conseq (by dsimp only [pkrSkipFieldSpec, prostSkipFieldSpec]; have hb := (prostDecodeSubStack_bounds m).2.2.2.1; omega)
      (fun _ => by
        dsimp only [pkrSkipFieldSpec, prostSkipFieldSpec]; apply pure_sepConj_elim_left; rintro ⟨h0, h1, h2, h3⟩
        exact pure_sepConj_intro_left ⟨h0, h1, h2, h3, by decide +kernel, by unfold FILE_CAP at hcap; omega,
          by unfold prostLoopPhys at hinv; omega, by unfold prostLoopSlots at hinv; omega⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [pkrSkipFieldSpec, prostSkipFieldSpec]
        cases skipField (2 * rest.length + 2) 100 tag32.toNat wt rest with
        | some _ => exact Entails.rfl
        | none =>
          dsimp only
          refine Entails.trans ?_ (sepExists_intro _ (s.1 - mallocPhysCost 72))
          refine Entails.trans ?_ (sepExists_intro _ (s.2 - mallocSlotsCost 72))
          refine pure_sepConj_intro_left ⟨?_, ?_⟩ Entails.rfl <;> (unfold prostLoopPhys prostLoopSlots at hinv; omega))
      (hprost.skip_field_ok wt tag32 100 bufPtrPtr slicePtr restPtr dqSlice rest s.1 s.2)
  decode_varint_slice := fun s _ sretPtr curPtr curBs _ _ hcap hcond hinv => by
    have hc72 := prostCost72_bounds
    refine AbiCallOk.conseq (by dsimp only [pkrDecodeVarintSliceSpec, decodeVarintSliceSpec]; have hb := (prostDecodeSubStack_bounds m).1; omega)
      (fun _ => by
        dsimp only [pkrDecodeVarintSliceSpec, decodeVarintSliceSpec]
        apply pure_sepConj_elim_left; rintro ⟨h0, h1, h2, h3, h4⟩
        exact pure_sepConj_intro_left ⟨h0, h1, h2, hcond, by unfold FILE_CAP at hcap; omega, h3, h4,
          by unfold prostLoopPhys at hinv; omega, by unfold prostLoopSlots at hinv; omega⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [pkrDecodeVarintSliceSpec, decodeVarintSliceSpec]
        cases decodeVarint curBs with
        | some p => obtain ⟨_, _⟩ := p; exact Entails.rfl
        | none =>
          dsimp only
          refine sepExists_elim fun boxPtr => sepExists_elim fun pad8 => pure_sepConj_elim_left fun hpad8 => ?_
          refine Entails.trans ?_ (sepExists_intro _ boxPtr); refine Entails.trans ?_ (sepExists_intro _ pad8)
          refine Entails.trans ?_ (sepExists_intro _ (s.1 - mallocPhysCost 72))
          refine Entails.trans ?_ (sepExists_intro _ (s.2 - mallocSlotsCost 72))
          exact pure_sepConj_intro_left ⟨hpad8, by unfold prostLoopPhys at hinv; omega,
            by unfold prostLoopSlots at hinv; omega⟩ Entails.rfl)
      (hprost.decode_varint_slice_ok sretPtr curPtr dqSlice curBs s.1 s.2)
  decode_varint_slow := fun s _ outerPtr slicePtr curPtr curBs _ _ hcap hinv => by
    have hc72 := prostCost72_bounds
    refine AbiCallOk.conseq (by dsimp only [pkrDecodeVarintSlowSpec, decodeVarintSlowCallSpec]; have hb := (prostDecodeSubStack_bounds m).2.2.2.2.1; omega)
      (fun _ => by
        dsimp only [pkrDecodeVarintSlowSpec, decodeVarintSlowCallSpec]; apply pure_sepConj_elim_left; rintro ⟨h0, h1⟩
        exact pure_sepConj_intro_left ⟨h0, by unfold FILE_CAP at hcap; omega, h1⟩
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (pure_sepConj_intro_left ⟨by unfold prostLoopPhys at hinv; omega,
              by unfold prostLoopSlots at hinv; omega⟩ Entails.rfl)))))
      (fun _ _ => by
        dsimp only [pkrDecodeVarintSlowSpec, decodeVarintSlowCallSpec, DecodeVarintSlowPost]
        cases varintSlow curBs with
        | some p =>
          obtain ⟨_, _⟩ := p; dsimp only
          exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.rfl))))
        | none =>
          dsimp only; rw [← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc]
          refine entails_pull_exists fun padBs => ?_
          rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨hx0, hpad⟩ => ?_
          refine Entails.trans ?_ (sepExists_intro _ padBs)
          refine Entails.trans ?_ (sepExists_intro _ (s.1 - mallocPhysCost 72))
          refine Entails.trans ?_ (sepExists_intro _ (s.2 - mallocSlotsCost 72))
          exact pure_sepConj_intro_left ⟨hx0, hpad, by unfold prostLoopPhys at hinv; omega,
            by unfold prostLoopSlots at hinv; omega⟩ (by sep_perm))
      (hspqr.decode_varint_slow_ok outerPtr slicePtr curPtr .full dqSlice curBs s.1 s.2)

theorem pre_key_record_deserialize_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : DECODE_SPK_PHYS ≤ physNeed) (hsn : DECODE_SPK_SLOTS ≤ slotsNeed)
    (hst : 208 + prostDecodeSubStack m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr preKeyRecordDeserializeAtom.id) ctx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  let B := pkrMallocngBackend m dqSlice (physAvail - physNeed) (slotsAvail - slotsNeed) stackNeed hst hspqr hprost
  refine pre_key_record_deserialize_gen_atom_ok B sretPtr slicePtr bs hst ?_ hpl halloc hcodecs hrt hm hwire
  intro sp0 hsp208_bd hpa_need hsa_need hbs_cap
  have hv_empty : ∀ p : BitVec 64, p.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
      RustVecU8Own m.Block p .full [] := fun p hp24 => by
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
    simp only [↓reduceIte, List.length_nil]
    exact pure_sepConj_intro_left ⟨hp24, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (by sep_cancel)
  have hv1 := hv_empty (sp0 + 48#64) (sp0_off_bd hsp208_bd (by decide +kernel))
  have hv2 := hv_empty (sp0 + 72#64) (sp0_off_bd hsp208_bd (by decide +kernel))
  rw [show (sp0 + 48#64) + 8#64 = sp0 + 56#64 by rw [BitVec.add_assoc]; rfl,
      show (sp0 + 48#64) + 16#64 = sp0 + 64#64 by rw [BitVec.add_assoc]; rfl] at hv1
  rw [show (sp0 + 72#64) + 8#64 = sp0 + 80#64 by rw [BitVec.add_assoc]; rfl,
      show (sp0 + 72#64) + 16#64 = sp0 + 88#64 by rw [BitVec.add_assoc]; rfl] at hv2
  obtain ⟨hlp_phys, hlp_slots⟩ := prostLoop_le_budget hbs_cap
  refine Entails.trans ?_ (sepExists_intro _ (physAvail, slotsAvail))
  refine pure_sepConj_intro_left
    ⟨by unfold DECODE_SPK_PHYS CodecsPreKey1.IO_STEP_PHYS FILE_CAP at hpn; omega,
     by unfold DECODE_SPK_SLOTS CodecsPreKey1.IO_STEP_SLOTS FILE_CAP at hsn; omega⟩ ?_
  dsimp only [B, pkrMallocngBackend]; sep_rw [hv1]; sep_rw [hv2]; sep_frame

theorem pre_key_record_deserialize_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : DECODE_SPK_PHYS ≤ physNeed) (hsn : DECODE_SPK_SLOTS ≤ slotsNeed)
    (hst : 208 + prostDecodeSubStack m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr preKeyRecordDeserializeSym) ctx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show preKeyRecordDeserializeSym =
      "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord11deserialize" from rfl,
    hpl.sym_43]
  exact pre_key_record_deserialize_atom_ok m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail physNeed slotsNeed stackNeed hpn hsn hst hpl halloc hcodecs hrt hm hwire hspqr hprost

/-- Specialization of `pre_key_record_deserialize_sym_ok` to concrete `[EXTDEPS-CONTRACT-SYNC-2+3]`
budgets (`DECODE_SPK_PHYS`, `DECODE_SPK_SLOTS`, and `32768 + max(64, malloc/realloc/free)`). -/
theorem pre_key_record_deserialize_sym_32k_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr preKeyRecordDeserializeSym) ctx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail DECODE_SPK_PHYS DECODE_SPK_SLOTS
        (32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)))) :=
  pre_key_record_deserialize_sym_ok m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail DECODE_SPK_PHYS DECODE_SPK_SLOTS _
    (Nat.le_refl _) (Nat.le_refl _) (by unfold prostDecodeSubStack; omega)
    hpl halloc hcodecs hrt hm hwire hspqr hprost

end LibsignalBinary.Proofs.Protocol.CodecsPreKey
