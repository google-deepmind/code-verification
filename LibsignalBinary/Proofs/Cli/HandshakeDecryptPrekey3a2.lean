/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDrops1
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `message_decrypt_prekey` Stage B Part 2a2: `SpeSliceOwn` Drop Loop & `+0x3054` Tail (`Cli.HandshakeDecryptPrekey3a2`)

Proves the `SpeSliceOwn` drop loop (`mdp_drop_spe_loop_33d8`), the all-sessions-failed error exit
(`mdp_all_sessions_failed_3054`, `+0x3054 -> +0x35bc`), and the `+0x2cd4` bridge
(`mdp_ver_mismatch_2cd4`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  Reaches ReachesAt StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_right
  pure_sepConj_intro_left sepExists_intro)
open AtomSep.ObjLink (CodeAtom LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open LibsignalBinary.Generated.Cli (
  lanon_f338034f43cf1bed19add95adef97012_20Atom
  lanon_f338034f43cf1bed19add95adef97012_20AtomId
  libsignal_cli_handshake_cst16_off40Atom
  libsignal_cli_handshake_cst16_off40AtomId)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord SignalProtocolErrorAnyOwn
  RustVecVecU8Own ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_atomAddr_self
  shiftAtomPl_atomAddr_ne)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_bind_framed)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp reaches_contradict_false reaches_mat_uninit
  ofNat64_toNat ofNat64_eq_zero_iff reaches_strip_alloc_pure alloc_u8_pure)
open LibsignalBinary.Proofs.Cli.HandshakeDrops1 (handshake_drop_glue_spe_any_hrm_ok)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (ofNat64_sub_one ofNat64_add_one_ne_zero)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (leBytes128_word128_exact split_ptsTo_word128)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub
  sessionStructure_peek_cap)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (hrm_ctx_lanon_20 hrm_ctx_hs_cst16_40
  MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs MdpArgsValid simdV10To15Eq_upd
  reaches_pers_extract sepImp_mp_swap liftMdpSymOk liftMdpAtomOk reaches_with_mdpSub StripMdpSub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock reaches_with_maxLogSub
  uninit_merge reaches_forget_at reaches_exit_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (mdpWin2cd4Atom mdpWin3054Atom
  mdpWin3288Atom mdpWin3370Atom mdpWin2cd4Atom_ok mdpWin3054Atom_ok mdpWin3288Atom_ok
  mdpWin3370Atom_ok SpeSliceOwn reaches_forget_stack_hdr pack_dec_failed_spe_wand
  lanon20_bytes_q0_b16 mdp_rawvec_dealloc_and_err_34d0)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

private theorem reaches_finish_ex {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {Q : MachineRegs → Prop} {R : MachineRegs → SepProp}
    (r : MachineRegs) (hq : Q r) (h : P ⊢ R r) :
    Reaches onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ ∃ₛ r', ⌜Q r'⌝ ∗ R r') :=
  Reaches.mono_pre (Entails.trans (pure_sepConj_intro_left hq h)
    (sepExists_intro (fun r' => ⌜Q r'⌝ ∗ R r') r)) (Reaches.refl onExit pc _)

instance (priority := 90) stripMdpSub_disc128 {ctx : SepProp} {p : BitVec 64} {v : BitVec 128} :
    StripMdpSub ctx (ptsToU128 p .discarded v) emp := ⟨by dsimp only [ptsToU128]; sep_cancel⟩

theorem lanon20_split_disc (pl : LinkPlacement) :
    ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_20AtomId) .discarded
      lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes =
      (ptsToU128 (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_20AtomId) .discarded
        (word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes 0) ∗
      ptsTo ((pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_20AtomId) + 16#64) .discarded
        (lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes.drop 16)) := by
  have heq : lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes =
      leBytes128 (word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes 0) ++
      lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes.drop 16 := by decide
  dsimp only [ptsToU128]
  conv_lhs => rw [heq]
  rw [ptsTo_append (by decide)]; rfl

theorem lanon20_split_sub (pl : LinkPlacement) (subAtom : CodeAtom) (startOff : Nat)
    (hne : lanon_f338034f43cf1bed19add95adef97012_20AtomId ≠ subAtom.id := by decide) :
    ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_20AtomId) .discarded
      lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes =
      (ptsToU128 ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff).atomAddr
          lanon_f338034f43cf1bed19add95adef97012_20AtomId) .discarded
        (word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes 0) ∗
      ptsTo (((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff).atomAddr
          lanon_f338034f43cf1bed19add95adef97012_20AtomId) + 16#64) .discarded
        (lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes.drop 16)) := by
  rw [← shiftAtomPl_atomAddr_ne pl messageDecryptPrekeyClosureAtom.id subAtom.id _ startOff hne]
  exact lanon20_split_disc _

theorem cst16_40_u128_sub (pl : LinkPlacement) (subAtom : CodeAtom) (startOff : Nat)
    (hne : libsignal_cli_handshake_cst16_off40AtomId ≠ subAtom.id := by decide) :
    ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off40AtomId) .discarded
      libsignal_cli_handshake_cst16_off40Atom.bytes =
      ptsToU128 ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff).atomAddr
          libsignal_cli_handshake_cst16_off40AtomId) .discarded
        (word128OfBytesLE libsignal_cli_handshake_cst16_off40Atom.bytes 0) := by
  rw [← shiftAtomPl_atomAddr_ne pl messageDecryptPrekeyClosureAtom.id subAtom.id _ startOff hne]
  dsimp only [ptsToU128]; rw [leBytes128_word128_exact (by decide)]

theorem uninit_merge_off (base : BitVec 64) (off m n off2 mn : Nat)
    (hoff : off + m = off2 := by decide) (hmn : m + n = mn := by decide)
    (hbnd : mn ≤ 2 ^ 64 := by decide) :
    (ptsToUninit (base + BitVec.ofNat 64 off) m ∗ ptsToUninit (base + BitVec.ofNat 64 off2) n) =
      ptsToUninit (base + BitVec.ofNat 64 off) mn := by
  subst hoff
  rw [show base + BitVec.ofNat 64 (off + m) = (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 m by
    rw [BitVec.ofNat_add, BitVec.add_assoc]]
  exact uninit_merge (base + BitVec.ofNat 64 off) m n mn hmn hbnd

/-- Drops `k + 1` elements of `SpeSliceOwn` at `+0x33d8..+0x33ec -> +0x34d0`. -/
theorem mdp_drop_spe_loop_33d8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 : MachineRegs} {spF errBuf w0 : BitVec 64} {rem pa sa : Nat}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hrem : 32 + m.freeStackNeed ≤ rem) :
    ∀ (k : Nat) (curPtr : BitVec 64) (rb : MachineRegs),
      k + 1 < 2 ^ 63 → curPtr.toNat + 48 * (k + 1) ≤ 2 ^ 64 →
      rb.sp = spF → rb.x19 = a.futPtr → rb.x20 = a.pollSretPtr → rb.x21 = curPtr →
      rb.x22 = errBuf → rb.x23 = w0 → rb.x24 = BitVec.ofNat 64 (k + 1) →
      rb.x26 = spF + 0x380#64 → rb.x27 = spF + 0x220#64 → SimdV10To15Eq rb0 rb →
      ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x33d8#64)
        (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x34d0#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ SpeSliceOwn m.Block curPtr (k + 1) ∗ m.Heap pa sa)
        (∃ₛ rOut : MachineRegs,
          ⌜rOut.sp = spF ∧ rOut.x19 = a.futPtr ∧ rOut.x20 = a.pollSretPtr ∧ rOut.x22 = errBuf ∧
            rOut.x23 = w0 ∧ rOut.x26 = spF + 0x380#64 ∧ rOut.x27 = spF + 0x220#64 ∧ SimdV10To15Eq rb0 rOut⌝ ∗
          regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit curPtr (48 * (k + 1)) ∗ m.Heap pa sa) := by
  intro k curPtr rb hk63 hbnd hsp h19 h20 h21 h22 h23 h24 h26 h27 hsimd
  induction k generalizing curPtr rb with
  | zero =>
    unfold ReachesAt; dsimp only [SpeSliceOwn]; rw [sepConj_emp]; have _ := hk63; have _ := hbnd
    refine reaches_with_mdpSub mdpWin3370Atom 0x3370 0x68 hpl hctx mdpWin3370Atom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub hno_ven => ?_
    have _ := hsub; have _ := hno_ven mdpWin3370Atom.id 0x6c; have _ := hsp_al; have _ := hrem
    have hr : rb = { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := curPtr,
                             x22 := errBuf, x23 := w0, x24 := 1#64, x26 := spF + 0x380#64, x27 := spF + 0x220#64 } := by
      cases rb; dsimp only at hsp h19 h20 h21 h22 h23 h24 h26 h27 ⊢
      rw [hsp, h19, h20, h21, h22, h23, h24, h26, h27]
    rw [hr]; sym_steps 1
    sym_call (liftMdpAtomOk mdpWin3370Atom 0x3370
      (handshake_drop_glue_spe_any_hrm_ok m curPtr pa sa hpl hctx hrt hm))
    have hcs := ‹CalleeSavedPreserved _ _›; sym_steps 4; sym_bind_regs rOut
    refine reaches_exit_sub pl ctx 0x34d0#64 ?_
    exact reaches_finish_ex rOut ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcs)⟩ (by sep_cancel)
  | succ k ih0 =>
    have hfirst : ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x33d8#64)
        (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x33d8#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ SignalProtocolErrorAnyOwn m.Block curPtr .full ∗ m.Heap pa sa)
        (∃ₛ rMid : MachineRegs,
          ⌜rMid.sp = spF ∧ rMid.x19 = a.futPtr ∧ rMid.x20 = a.pollSretPtr ∧ rMid.x21 = curPtr + 48#64 ∧
            rMid.x22 = errBuf ∧ rMid.x23 = w0 ∧ rMid.x24 = BitVec.ofNat 64 (k + 1) ∧
            rMid.x26 = spF + 0x380#64 ∧ rMid.x27 = spF + 0x220#64 ∧ SimdV10To15Eq rb0 rMid⌝ ∗
          regsOwn rMid ∗ StackBelow spF rem ∗ ptsToUninit curPtr 48 ∗ m.Heap pa sa) := by
      unfold ReachesAt
      refine reaches_with_mdpSub mdpWin3370Atom 0x3370 0x68 hpl hctx mdpWin3370Atom_ok rfl
        (by sep_frame; exact Entails.rfl) fun hsub hno_ven => ?_
      have _ := hsub; have _ := hno_ven mdpWin3370Atom.id 0x6c; have _ := hsp_al; have _ := hrem
      have hr : rb = { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := curPtr,
                               x22 := errBuf, x23 := w0, x24 := BitVec.ofNat 64 (k + 2),
                               x26 := spF + 0x380#64, x27 := spF + 0x220#64 } := by
        cases rb; dsimp only at hsp h19 h20 h21 h22 h23 h24 h26 h27 ⊢
        rw [hsp, h19, h20, h21, h22, h23, h24, h26, h27]
      rw [hr]; sym_steps 1
      sym_call (liftMdpAtomOk mdpWin3370Atom 0x3370
        (handshake_drop_glue_spe_any_hrm_ok m curPtr pa sa hpl hctx hrt hm))
      have hcs := ‹CalleeSavedPreserved _ _›; sym_steps 3
      have hsub1 : BitVec.ofNat 64 (k + 2) - 1#64 = BitVec.ofNat 64 (k + 1) :=
        ofNat64_sub_one (n := k + 2) (by omega) (by omega)
      sym_branch hbne
      · sym_bind_regs rMid; refine reaches_exit_sub pl ctx 0x33d8#64 ?_
        exact reaches_finish_ex rMid ⟨rfl, rfl, rfl, rfl, rfl, rfl, hsub1, rfl, rfl,
          simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcs)⟩ (by sep_cancel)
      · simp only [bne_eq_false_iff_eq] at hbne
        have ht := congrArg BitVec.toNat hbne
        rw [ofNat64_toNat (by omega)] at ht; change k + 2 = 1 at ht; omega
    unfold ReachesAt
    have hcons : SpeSliceOwn m.Block curPtr (k + 2) =
        (SignalProtocolErrorAnyOwn m.Block curPtr .full ∗ SpeSliceOwn m.Block (curPtr + 48#64) (k + 1)) := rfl
    rw [hcons]
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hfirst ?_
    sym_open_inv as ⟨rMid, m_sp, m19, m20, m21, m22, m23, m24, m26, m27, msimd⟩
    have ih := ih0 (curPtr + 48#64) rMid
      (by omega) (by bv_omega) m_sp m19 m20 m21 m22 m23 m24 m26 m27 msimd
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) ih ?_
    sym_open_inv as ⟨rOut, o_sp, o19, o20, o22, o23, o26, o27, osimd⟩
    have hm_u : (ptsToUninit curPtr 48 ∗ ptsToUninit (curPtr + 48#64) (48 * (k + 1))) =
        ptsToUninit curPtr (48 * (k + 2)) :=
      uninit_merge curPtr 48 (48 * (k + 1)) (48 * (k + 2))
    sep_rw [hm_u]
    exact reaches_finish_ex rOut ⟨o_sp, o19, o20, o22, o23, o26, o27, osimd⟩ (by sep_cancel)

private theorem mdp_after_spe_drop_34d0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 rOut : MachineRegs} {rem pa' sa' errCap : Nat} {errBuf errLenWord buf17 : BitVec 64}
    {pko20 : List (BitVec 8)} {msgVer32 : BitVec 32}
    {prev : List (List (BitVec 8))} {sd : ProtoSessionData} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (ha : MdpArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 208 + m.freeStackNeed ≤ rem)
    (hcap48 : 48 * errCap < 2 ^ 63) (hbuf_nz : errCap ≠ 0 → errBuf ≠ 0#64)
    (hbuf17_nz : buf17 ≠ 0#64) (hbuf17_bnd : buf17.toNat + 17 ≤ 2 ^ 64)
    (hpko : pko20.length = 20)
    (hsp : rOut.sp = rb0.sp - 0xcf0#64) (hx19 : rOut.x19 = a.futPtr) (hx20 : rOut.x20 = a.pollSretPtr)
    (hx22 : rOut.x22 = errBuf) (hx23 : rOut.x23 = 0x8000000000000018#64)
    (hx26 : rOut.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hx27 : rOut.x27 = (rb0.sp - 0xcf0#64) + 0x220#64)
    (hsimd : SimdV10To15Eq rb0 rOut)
    (hwand : (PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
      ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
      ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ m.Heap pa' sa') ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x34d0#64)
      (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗ ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToU64 (spF + 0x60#64) .full a.remoteAddrPtr ∗ ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToUninit (spF + 0x70#64) 0x18 ∗ ptsToU64 (spF + 0x88#64) .full a.localAddrPtr ∗
        ptsToUninit (spF + 0x90#64) 0x18 ∗ ptsToU64 (spF + 0xa8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗ ptsToU32 (spF + 0xb8#64) .full msgVer32 ∗
        ptsToUninit (spF + 0xbc#64) 4 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xc8#64) 0x1b8 ∗
        ptsToU128 (spF + 0x280#64) .full (word128OfBytesLE libsignal_cli_handshake_cst16_off40Atom.bytes 0) ∗
        ptsToU64 (spF + 0x290#64) .full buf17 ∗
        ptsToU64 (spF + 0x298#64) .full 17#64 ∗
        ptsToU8 (spF + 0x2a0#64) .full 3#8 ∗
        ptsToUninit (spF + 0x2a1#64) 15 ∗
        ptsToUninit (spF + 0x2b0#64) 0x100 ∗
        ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x3b8#64) 4 ∗
        ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗ ptsToUninit (spF + 0x3bd#64) 3 ∗
        ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗ ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗
        ptsToU64 (spF + 0x3d8#64) .full (BitVec.ofNat 64 errCap) ∗
        ptsToU64 (spF + 0x3e0#64) .full errBuf ∗
        ptsToU64 (spF + 0x3e8#64) .full errLenWord ∗
        ptsToUninit (spF + 0x3f0#64) 0x890 ∗
        ptsToU128 buf17 .full (word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes 0) ∗
        ptsToU8 (buf17 + 16#64) .full 0x64#8 ∗ m.Block buf17 17 ∗
        (if errCap = 0 then emp else ptsToUninit errBuf (48 * errCap) ∗ m.Block errBuf (48 * errCap)) ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa' sa' ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro spF
  have hsret48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  refine reaches_mat_uninit (spF + 0x2a1#64) 15 (by sep_frame; exact Entails.rfl) fun tail15 ht15 => ?_
  have hl8_18 : (leBytes64 0x8000000000000018#64).length = 8 := rfl
  have hl8_17 : (leBytes64 17#64).length = 8 := rfl
  have hl8_buf : (leBytes64 buf17).length = 8 := rfl
  have hc40_split : ptsToU128 (spF + 0x280#64) .full
      (word128OfBytesLE libsignal_cli_handshake_cst16_off40Atom.bytes 0) =
      (ptsToU64 (spF + 0x280#64) .full 0x8000000000000018#64 ∗
        ptsToU64 (spF + 0x288#64) .full 17#64) := by
    have hb : libsignal_cli_handshake_cst16_off40Atom.bytes =
        leBytes64 0x8000000000000018#64 ++ leBytes64 17#64 := by decide
    dsimp only [ptsToU128, ptsToU64]
    rw [leBytes128_word128_exact (by decide), hb,
        ptsTo_append (addr := spF + 0x280#64) (by simp [hl8_18, hl8_17]),
        hl8_18, show (spF + 0x280#64) + BitVec.ofNat 64 8 = spF + 0x288#64 by bv_omega]
  let tail40 := leBytes64 17#64 ++ leBytes64 buf17 ++ leBytes64 17#64 ++ ([3#8] ++ tail15)
  have hpack40 : (ptsToU64 (spF + 0x288#64) .full 17#64 ∗
      ptsToU64 (spF + 0x290#64) .full buf17 ∗
      ptsToU64 (spF + 0x298#64) .full 17#64 ∗
      ptsToU8 (spF + 0x2a0#64) .full 3#8 ∗
      ptsTo (spF + 0x2a1#64) .full tail15) =
      ptsTo (spF + 0x288#64) .full tail40 := by
    dsimp only [tail40, ptsToU64, ptsToU8]; simp only [List.append_assoc]
    rw [ptsTo_append (addr := spF + 0x288#64) (by simp [hl8_17, hl8_buf, ht15]),
        hl8_17, show (spF + 0x288#64) + BitVec.ofNat 64 8 = spF + 0x290#64 by bv_omega,
        ptsTo_append (addr := spF + 0x290#64) (by simp [hl8_17, hl8_buf, ht15]),
        hl8_buf, show (spF + 0x290#64) + BitVec.ofNat 64 8 = spF + 0x298#64 by bv_omega,
        ptsTo_append (addr := spF + 0x298#64) (by simp [hl8_17, ht15]),
        hl8_17, show (spF + 0x298#64) + BitVec.ofNat 64 8 = spF + 0x2a0#64 by bv_omega,
        ptsTo_append (addr := spF + 0x2a0#64) (by simp [ht15]),
        show ([3#8] : List (BitVec 8)).length = 1 from rfl,
        show (spF + 0x2a0#64) + BitVec.ofNat 64 1 = spF + 0x2a1#64 by bv_omega]
  sep_rw [hc40_split, lanon20_bytes_q0_b16 buf17 hbuf17_bnd, hpack40]
  refine reaches_apply_sub
    (pack_dec_failed_spe_wand m.Block a.pollSretPtr buf17 tail15 hsret48 hbuf17_nz hbuf17_bnd ht15)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_stack_hdr spF a msgVer32 hsp_bnd (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at (spF + 0x280#64) 8 ?_
  refine reaches_forget_at (spF + 0x3e0#64) 8 ?_
  refine reaches_forget_at (spF + 0x3e8#64) 8 ?_
  sep_rw [uninit_merge_off spF 0xc8 0x1b8 8 0x280 0x1c0,
    uninit_merge_off spF 0x3e0 8 8 0x3e8 16,
    uninit_merge_off spF 0x3e0 16 0x890 0x3f0 0x8a0]
  have h34d0 := mdp_rawvec_dealloc_and_err_34d0 m a (rem := rem)
    (pa := pa') (sa := sa') (prev := prev) (curr := some sd)
    (errCap := errCap) (errBuf := errBuf) (rb := rOut) (w0 := 0x8000000000000018#64)
    (tail40 := tail40) (pko20 := pko20) (Frame := Frame) hpl hctx hrt hm ha hsp0 hf_le hrem hcap48 hbuf_nz
    (by decide) (by simp [tail40, hl8_17, hl8_buf, ht15]) hpko hsp hx19 hx20 hx22 hx23 hx26 hx27 hsimd hwand
  exact Reaches.mono_pre (by sep_perm) h34d0

set_option maxHeartbeats 400000 in
/-- All-sessions-failed error exit (`+0x3054 -> +0x3288 -> +0x3370 -> +0x34d0 -> +0x3558 -> +0x35bc`),
constructing `"decryption failed"`, dropping `SpeSliceOwn m.Block errBuf errLen` and `RawVec<SPE>`,
and dropping `SessionRecordRawOwn`. -/
theorem mdp_all_sessions_failed_3054 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 rb : MachineRegs} {rem pa sa errCap errLen : Nat} {errBuf : BitVec 64}
    {pko20 : List (BitVec 8)} {msgVer32 : BitVec 32}
    {prev : List (List (BitVec 8))} {sd : ProtoSessionData} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 208 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hpa17 : mallocPhysCost 17 ≤ pa) (hsa17 : mallocSlotsCost 17 ≤ sa)
    (hlen_le : errLen ≤ errCap) (hcap48 : 48 * errCap < 2 ^ 63)
    (hbuf_nz : errCap ≠ 0 → errBuf ≠ 0#64) (hbuf_bnd : errCap ≠ 0 → errBuf.toNat + 48 * errCap ≤ 2 ^ 64)
    (hpko : pko20.length = 20)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hx27 : rb.x27 = (rb0.sp - 0xcf0#64) + 0x220#64)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : ∀ pa' sa', pa - mallocPhysCost 17 ≤ pa' → sa - mallocSlotsCost 17 ≤ sa' →
      (PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ m.Heap pa' sa') ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3054#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗ ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToU64 (spF + 0x60#64) .full a.remoteAddrPtr ∗ ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToUninit (spF + 0x70#64) 0x18 ∗ ptsToU64 (spF + 0x88#64) .full a.localAddrPtr ∗
        ptsToUninit (spF + 0x90#64) 0x18 ∗ ptsToU64 (spF + 0xa8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗ ptsToU32 (spF + 0xb8#64) .full msgVer32 ∗
        ptsToUninit (spF + 0xbc#64) 4 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xc8#64) 0x2e8 ∗
        ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x3b8#64) 4 ∗
        ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗ ptsToUninit (spF + 0x3bd#64) 3 ∗
        ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗ ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗
        ptsToU64 (spF + 0x3d8#64) .full (BitVec.ofNat 64 errCap) ∗
        ptsToU64 (spF + 0x3e0#64) .full errBuf ∗
        ptsToU64 (spF + 0x3e8#64) .full (BitVec.ofNat 64 errLen) ∗
        ptsToUninit (spF + 0x3f0#64) 0x890 ∗
        (if errCap = 0 then emp
         else SpeSliceOwn m.Block errBuf errLen ∗
           ptsToUninit (errBuf + BitVec.ofNat 64 (48 * errLen)) (48 * (errCap - errLen)) ∗
           m.Block errBuf (48 * errCap)) ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
  sym_open_inv as ⟨hrec368⟩
  sep_rw [sessionStructure_peek_cap (block := m.Block) (a.futPtr + 0xf8#64) sd]
  sym_open_inv as ⟨ssCap, ssRest, hss63⟩
  refine reaches_with_maxLogSub mdpWin3054Atom 0x3054 hlog (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_mdpSub mdpWin3054Atom 0x3054 0 hpl hctx mdpWin3054Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
                           x26 := spF + 0x380#64, x27 := spF + 0x220#64 } := by
    cases rb; dsimp only at hsp hx19 hx20 hx26 hx27 ⊢; rw [hsp, hx19, hx20, hx26, hx27]
  rw [hr]; dsimp only [spF]; sym_steps 6; sym_branch hcmn
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hss63) hcmn)
  · sym_steps 1
    rw [show (SpqrSendStateEncodeSubAtom.shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin3054Atom.id 0x3054).symAddr
        "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" =
      (SpqrSendStateEncodeSubAtom.shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin3288Atom.id 0x3288).symAddr
        "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" from rfl]
    sym_bind_regs r1
    refine reaches_exit_sub pl ctx 0x3288#64 ?_
    have hrestore_rec : (RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full prev ∗
        ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest ∗
        ((ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest) -∗
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd)) ⊢
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) := by
      dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
      rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega,
          pure_eq_emp hrec368, emp_sepConj]
      exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm)
        (sepImp_mp_swap (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest) _))
    refine reaches_apply_sub hrestore_rec (by sep_frame; exact Entails.rfl) ?_
    refine reaches_with_maxLogSub mdpWin3288Atom 0x3288 hlog (by sep_frame; exact Entails.rfl) ?_
    refine reaches_with_mdpSub mdpWin3288Atom 0x3288 0 hpl hctx mdpWin3288Atom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub2 _ => ?_
    have _ := hsub2
    sym_steps 2; sym_bind_regs r2
    refine reaches_exit_sub pl ctx 0x3370#64 ?_
    refine reaches_pers_extract (hrm_ctx_lanon_20 hctx) ?_
    refine reaches_pers_extract (hrm_ctx_hs_cst16_40 hctx) ?_
    sep_rw [← uninit_merge_off (rb0.sp - 0xcf0#64) 0xc8 0x1b8 0x130 0x280 0x2e8,
      ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x280 16 0x120 0x290 0x130,
      ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x290 8 0x118 0x298 0x120,
      ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x298 8 0x110 0x2a0 0x118,
      ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x2a0 1 0x10f 0x2a1 0x110,
      ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x2a1 15 0x100 0x2b0 0x10f]
    sep_rw [lanon20_split_sub pl mdpWin3370Atom 0x3370, cst16_40_u128_sub pl mdpWin3370Atom 0x3370]
    refine reaches_with_mdpSub mdpWin3370Atom 0x3370 0 hpl hctx mdpWin3370Atom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub3 hno_ven => ?_
    have _ := hsub3; have _ := hno_ven mdpWin3370Atom.id 0x0; have _ := hno_ven mdpWin3370Atom.id 0xc
    have _ := hspF_al; have _ := hrem
    sym_call (liftMdpSymOk mdpWin3370Atom 0x3370 (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt))
    have hcs0 := ‹CalleeSavedPreserved _ _›; sym_steps 2
    obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa) (sa := sa) (n := 17)
      (by decide) (by decide) hpa17 hsa17
    sym_call (liftMdpSymOk mdpWin3370Atom 0x3370 (rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm))
    have hcs1 := ‹CalleeSavedPreserved _ _›
    let buf17 := (fun {r0 r1 : MachineRegs} (_ : CalleeSavedPreserved r0 r1) => r1.x0) hcs1
    sym_branch hcbz_oom
    · simp only [beq_iff_eq] at hcbz_oom; simp only [hcbz_oom, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · refine reaches_strip_alloc_pure (o := buf17) (n := 17)
        (by sep_frame; exact Entails.rfl) fun hbuf17_nz _ hbuf17_bnd => ?_
      sep_rw [← uninit_merge buf17 16 1 17]
      sym_steps 19; sym_branch hcbz_len
      · have hlen0 : errLen = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_len
        subst hlen0
        sym_bind_regs r3; refine reaches_exit_sub pl ctx 0x34d0#64 ?_
        have htail := mdp_after_spe_drop_34d0 m a (rem := rem)
          (pa' := pa - mallocPhysCost 17) (sa' := sa - mallocSlotsCost 17)
          (errCap := errCap) (errBuf := errBuf) (errLenWord := 0#64) (buf17 := buf17)
          (pko20 := pko20) (msgVer32 := msgVer32) (prev := prev) (sd := sd) (rOut := r3) (Frame := Frame)
          hpl hctx hrt hm ha hsp0 hf_le (by omega) hcap48 hbuf_nz hbuf17_nz hbuf17_bnd hpko
          rfl rfl rfl rfl rfl rfl rfl
          (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_step
            (simdV10To15Eq_upd (simdV10To15Eq_upd hsimd)) hcs0) hcs1))
          (hwand (pa - mallocPhysCost 17) (sa - mallocSlotsCost 17) (Nat.le_refl _) (Nat.le_refl _))
        exact Reaches.mono_pre (by
          by_cases hc0 : errCap = 0
          · simp only [hc0, ↓reduceIte]; sep_cancel
          · dsimp only [SpeSliceOwn]
            simp only [hc0, ↓reduceIte, emp_sepConj, Nat.mul_zero, Nat.sub_zero]
            have hz : errBuf + BitVec.ofNat 64 0 = errBuf := BitVec.add_zero errBuf
            rw [hz]
            sep_cancel) htail
      · rcases errLen with _ | k
        · simp at hcbz_len
        have hc_ne : errCap ≠ 0 := by omega
        simp only [hc_ne, ↓reduceIte]
        sym_steps 1; sym_bind_regs r3; refine reaches_exit_sub pl ctx 0x33d8#64 ?_
        have hloop := mdp_drop_spe_loop_33d8 m a (rb0 := rb0) (spF := rb0.sp - 0xcf0#64) (errBuf := errBuf)
          (w0 := 0x8000000000000018#64) (rem := rem) (pa := pa - mallocPhysCost 17) (sa := sa - mallocSlotsCost 17)
          hpl hctx hrt hm hspF_al (by omega) k errBuf r3 (by omega)
          (by have := hbuf_bnd hc_ne; omega)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_step
            (simdV10To15Eq_upd (simdV10To15Eq_upd hsimd)) hcs0) hcs1))
        refine reaches_pers_extract (Entails.rfl : ctx ⊢ ctx) ?_
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hloop ?_
        sym_open_inv as ⟨r4, q_sp, q19, q20, q22, q23, q26, q27, qsimd⟩
        have hm_eb : (ptsToUninit errBuf (48 * (k + 1)) ∗
            ptsToUninit (errBuf + BitVec.ofNat 64 (48 * (k + 1))) (48 * (errCap - (k + 1)))) =
            ptsToUninit errBuf (48 * errCap) :=
          uninit_merge errBuf (48 * (k + 1)) (48 * (errCap - (k + 1))) (48 * errCap) (by omega)
            (by have := hbuf_bnd hc_ne; omega)
        sep_rw [hm_eb]
        have htail := mdp_after_spe_drop_34d0 m a (rem := rem)
          (pa' := pa - mallocPhysCost 17) (sa' := sa - mallocSlotsCost 17)
          (errCap := errCap) (errBuf := errBuf) (errLenWord := BitVec.ofNat 64 (k + 1)) (buf17 := buf17)
          (pko20 := pko20) (msgVer32 := msgVer32) (prev := prev) (sd := sd) (rOut := r4) (Frame := Frame)
          hpl hctx hrt hm ha hsp0 hf_le (by omega) hcap48 hbuf_nz hbuf17_nz hbuf17_bnd hpko
          q_sp q19 q20 q22 q23 q26 q27 qsimd
          (hwand (pa - mallocPhysCost 17) (sa - mallocSlotsCost 17) (Nat.le_refl _) (Nat.le_refl _))
        exact Reaches.mono_pre (by simp only [hc_ne, ↓reduceIte]; sep_cancel) htail

/-- Bridges `+0x2cd4` (`[spF + 0x3f0] = -1#64`) to `mdp_all_sessions_failed_3054` (`+0x3054`). -/
theorem mdp_ver_mismatch_2cd4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 rb : MachineRegs} {rem pa sa errCap errLen : Nat} {errBuf : BitVec 64}
    {pko20 : List (BitVec 8)} {msgVer32 : BitVec 32}
    {prev : List (List (BitVec 8))} {sd : ProtoSessionData} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 208 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hpa17 : mallocPhysCost 17 ≤ pa) (hsa17 : mallocSlotsCost 17 ≤ sa)
    (hlen_le : errLen ≤ errCap) (hcap48 : 48 * errCap < 2 ^ 63)
    (hbuf_nz : errCap ≠ 0 → errBuf ≠ 0#64) (hbuf_bnd : errCap ≠ 0 → errBuf.toNat + 48 * errCap ≤ 2 ^ 64)
    (hpko : pko20.length = 20)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : ∀ pa' sa', pa - mallocPhysCost 17 ≤ pa' → sa - mallocSlotsCost 17 ≤ sa' →
      (PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ m.Heap pa' sa') ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2cd4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗ ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToU64 (spF + 0x60#64) .full a.remoteAddrPtr ∗ ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToUninit (spF + 0x70#64) 0x18 ∗ ptsToU64 (spF + 0x88#64) .full a.localAddrPtr ∗
        ptsToUninit (spF + 0x90#64) 0x18 ∗ ptsToU64 (spF + 0xa8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗ ptsToU32 (spF + 0xb8#64) .full msgVer32 ∗
        ptsToUninit (spF + 0xbc#64) 4 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xc8#64) 0x2e8 ∗
        ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x3b8#64) 4 ∗
        ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗ ptsToUninit (spF + 0x3bd#64) 3 ∗
        ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗ ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗
        ptsToU64 (spF + 0x3d8#64) .full (BitVec.ofNat 64 errCap) ∗
        ptsToU64 (spF + 0x3e0#64) .full errBuf ∗
        ptsToU64 (spF + 0x3e8#64) .full (BitVec.ofNat 64 errLen) ∗
        ptsToU64 (spF + 0x3f0#64) .full vecNoneNicheWord ∗
        ptsToUninit (spF + 0x3f8#64) 0x888 ∗
        (if errCap = 0 then emp
         else SpeSliceOwn m.Block errBuf errLen ∗
           ptsToUninit (errBuf + BitVec.ofNat 64 (48 * errLen)) (48 * (errCap - errLen)) ∗
           m.Block errBuf (48 * errCap)) ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro spF
  have hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  refine reaches_with_mdpSub mdpWin2cd4Atom 0x2cd4 0 hpl hctx mdpWin2cd4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 ⊢; rw [hsp, hx19, hx20]
  rw [hr]; dsimp only [spF, vecNoneNicheWord]; sym_steps 7
  sym_bind_regs r1; refine reaches_exit_sub pl ctx 0x3054#64 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3f0#64) 8 ?_
  sep_rw [uninit_merge_off (rb0.sp - 0xcf0#64) 0x3f0 8 0x888 0x3f8 0x890]
  have h3054 := mdp_all_sessions_failed_3054 m a (prev := prev) (sd := sd)
    (errCap := errCap) (errLen := errLen) (errBuf := errBuf) (pko20 := pko20)
    (rb := r1) (msgVer32 := msgVer32) (Frame := Frame) hpl hctx hrt hm hlog ha
    hsp0 hf_le hrem hpa17 hsa17 hlen_le hcap48 hbuf_nz hbuf_bnd hpko rfl rfl rfl rfl rfl
    (simdV10To15Eq_upd hsimd) hwand
  exact Reaches.mono_pre (by sep_perm) h3054

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
