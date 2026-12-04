/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 -- proof-setup: allow-public-import
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendRawVec

/-!
# `States::HeaderReceived` Arm Phase 1 (`0x0524..0x0694`) (`Cli.SpqrSendArmHeaderReceived2`)

Defines the mid-arm cut-point `HeaderReceivedAt0694` (`+ 0x0694#64`, right after
`Authenticator::update`) and proves `header_received_phase1_to_0694` (`0x0524..0x0694`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved Reaches
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow ptsTo_append ptsToUninit_add
  sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (callocNonOomSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator PolyEncoder Chunk V1Send V1State
  PqRatchetState sckaKeyInfoPrefix u64ToBeBytes spqrPolyApi spqrAuthApi
  spqrDeps spqrHkdfWith pqRatchetStateToPb sendAfterStates send sendPanicsPureB MlKem)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight)
open LibsignalBinary.Generated.Cli (cst32_off0Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom CliSpqrSendPlacement
  CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn AuthenticatorOwn PolyDecoderOwn
  OptChainPBOwn OptVersionNegotiationPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad spqrSendTapeAfter)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (MlkemEncaps1OutOwn spqrSendNextPtrAfter
  CliSpqrSendBudgets CliSpqrSendExtDeps)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (sckaKeyInfoAtom CliSpqrSendArmsExtraDeps
  SimdCalleeSaved SavedCalleeRegsOwn SendArmEntry)
open LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers (ctx_send_code ctx_cst32_0 ctx_memcpy_ok
  reaches_forget_ptsTo reaches_materialize_pull roData_ptsTo_with_bounds
  leBytes64_rev64_eq_u64ToBeBytes authenticatorOwn_of_chunks headerReceived_rootKey_add32_le_max)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (bokTight_auth_rootKey_len_headerReceived)
open LibsignalBinary.Proofs.Cli.SpqrSendRawVec (RustVecU8CapOwn rustVecU8Own_eq_exists_cap)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (headerReceivedStuckPhys
  headerReceivedStuckSlots headerReceivedArmPhys headerReceivedArmSlots headerReceivedArmStack
  headerReceived_send_unpack simd_eq simd_call header_received_to_05d4)

attribute [local irreducible] CliSpqrSendLoadedCtx SpqrOnceStorageInv
  CryptoGames.MLKEM.Mlkem768Encaps1Terminates spqrHkdfWith Authenticator.update
set_option maxRecDepth 100000

private theorem scka_info_bytes_eq :
    sckaKeyInfoAtom.bytes.take 32 ++ [0x79#8] = sckaKeyInfoPrefix := by decide

private theorem cst32_zero_bytes_eq :
    cst32_off0Atom.bytes = List.replicate 32 0#8 := by decide

private theorem reaches_ctx_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx] {φ : Prop} {post : BitVec 64 → SepProp}
    (hφ : ctx ⊢ ⌜φ⌝ ∗ emp)
    (hk : φ → Reaches onExit pc (ctx ∗ R) post) : Reaches onExit pc (ctx ∗ R) post := by
  have hp : (ctx ∗ (⌜φ⌝ ∗ emp)) ∗ R = ⌜φ⌝ ∗ (ctx ∗ R) := by rw [sepConj_emp]; sep_perm
  refine Reaches.mono_pre (Entails.trans (sepConj_mono_left R (Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx hφ))) (Entails.of_eq hp)) (Reaches.pure_left hk)

private theorem push_past_ctx_regs (A ctx : SepProp) (rb : MachineRegs) (R : SepProp) :
    A ∗ ctx ∗ regsOwn rb ∗ R = ctx ∗ regsOwn rb ∗ A ∗ R := by sep_perm

private theorem reaches_forget_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {v : BitVec 64} (p : BitVec 64)
    (hperm : P ⊢ ptsToU64 p .full v ∗ R) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit p 8 ∗ R) post) : Reaches onExit pc P post :=
  reaches_forget_ptsTo (bs := leBytes64 v) p 8 hperm rfl hk

set_option maxHeartbeats 300000 in
private theorem header_received_05d4_to_061c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (sretPtr hdrPtr esPtr ssPtr : BitVec 64) (hdrCap pa2 sa2 calleeStack : Nat)
    (rb0 rb5d4 : MachineRegs) (hdr : List (BitVec 8)) (epoch : BitVec 64)
    (rand : List.Vector (BitVec 8) 32)
    (ct1Vec : List.Vector (BitVec 8) 960) (esVec : List.Vector (BitVec 8) 2080)
    (ssVec : List.Vector (BitVec 8) 32) (R_frame : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hhdr_len : hdr.length = 64) (hhdr_ne : hdrPtr ≠ 0#64) (hhdr_bnd : hdrPtr.toNat + 64 ≤ 2 ^ 64)
    (hes_ne : esPtr ≠ 0#64) (hes_bnd : esPtr.toNat + 2080 ≤ 2 ^ 64)
    (hss_ne : ssPtr ≠ 0#64) (hss_bnd : ssPtr.toNat + 32 ≤ 2 ^ 64)
    (hsterm : CryptoGames.MLKEM.Mlkem768Encaps1Terminates hdr)
    (hkem : K.encaps1 hdr rand = some (ct1Vec, esVec, ssVec))
    (hpa_al1 : mallocPhysCost 960 ≤ pa2) (hsa_al1 : mallocSlotsCost 960 ≤ sa2)
    (hsn_80 : 80 ≤ calleeStack) (hsn_ec : B.mlkemEncaps1Stack ≤ calleeStack)
    (hsn_al : m.mallocStackNeed ≤ calleeStack)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsp5 : rb5d4.sp = rb0.sp - 0x1f80#64) (hsimd5 : SimdCalleeSaved rb0 rb5d4)
    (hx0_5 : rb5d4.x0 = hdrPtr) (hx1_5 : rb5d4.x1 = 64#64)
    (hx2_5 : rb5d4.x2 = (rb0.sp - 0x1f80#64) + 0x1d70#64)
    (hx3_5 : rb5d4.x3 = esPtr) (hx4_5 : rb5d4.x4 = 2080#64)
    (hx5_5 : rb5d4.x5 = ssPtr) (hx6_5 : rb5d4.x6 = 32#64)
    (hx8_5 : rb5d4.x8 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx19_5 : rb5d4.x19 = sretPtr) (hx20_5 : rb5d4.x20 = ssPtr)
    (hx21_5 : rb5d4.x21 = hdrPtr) (hx22_5 : rb5d4.x22 = epoch)
    (hx24_5 : rb5d4.x24 = esPtr) (hx25_5 : rb5d4.x25 = BitVec.ofNat 64 hdrCap)
    (hx26_5 : rb5d4.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx27_5 : rb5d4.x27 = 64#64) (hx29_5 : rb5d4.x29 = rb0.sp - 0x60#64)
    {post : BitVec 64 → SepProp}
    (hk : ∀ (rb61c : MachineRegs) (ct1TmpPtr : BitVec 64),
      let sp := rb0.sp - 0x1f80#64
      rb61c.sp = sp → SimdCalleeSaved rb0 rb61c →
      rb61c.x19 = sretPtr → rb61c.x20 = ssPtr → rb61c.x21 = hdrPtr → rb61c.x22 = epoch →
      rb61c.x24 = esPtr → rb61c.x25 = ct1TmpPtr → rb61c.x26 = sp + 0x1260#64 →
      rb61c.x27 = 64#64 → rb61c.x29 = rb0.sp - 0x60#64 →
      ct1TmpPtr ≠ 0#64 → ct1TmpPtr.toNat + 960 ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x061c#64)
        (ctx ∗ regsOwn rb61c ∗ StackBelow sp calleeStack ∗
         ptsToUninit sp 0x20 ∗ ptsTo (sp + 0x20#64) .full (leBytes64 64#64) ∗
         ptsTo (sp + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 hdrCap)) ∗
         ptsTo hdrPtr .full hdr ∗
         ptsTo (sp + 0x1d70#64) .full rand.toList ∗
         ptsTo esPtr .full esVec.toList ∗
         ptsTo ssPtr .full ssVec.toList ∗
         ptsTo (sp + 0x1260#64) .full [0#8] ∗ ptsTo (sp + 0x1261#64) .full ct1Vec.toList ∗
         ptsTo ct1TmpPtr .full ct1Vec.toList ∗ m.Block ct1TmpPtr 960 ∗
         m.Heap (pa2 - mallocPhysCost 960) (sa2 - mallocSlotsCost 960) ∗
         R_frame) post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x05d4#64)
      (ctx ∗ regsOwn rb5d4 ∗ StackBelow sp calleeStack ∗
       ptsToUninit sp 0x30 ∗
       ptsTo hdrPtr .full hdr ∗
       ptsTo (sp + 0x1d70#64) .full rand.toList ∗
       ptsToUninit esPtr 2080 ∗
       ptsToUninit ssPtr 32 ∗
       ptsToUninit (sp + 0x1260#64) 961 ∗
       m.Heap pa2 sa2 ∗ R_frame) post := by
  intro sp
  have hcode := ctx_send_code hctx
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven_ec := hpl.no_veneers spqrSendCoinsAtom.id 0x05d4
  have hven_na3 := hpl.no_veneers spqrSendCoinsAtom.id 0x05e8
  have hven_al1 := hpl.no_veneers spqrSendCoinsAtom.id 0x05f4
  have hven_mc1 := hpl.no_veneers spqrSendCoinsAtom.id 0x0614
  have hven_na4 := hpl.no_veneers spqrSendCoinsAtom.id 0x0618
  have hrb5 :
      rb5d4 = { rb5d4 with sp := sp, x0 := hdrPtr, x1 := 64#64, x2 := sp + 0x1d70#64, x3 := esPtr, x4 := 2080#64, x5 := ssPtr, x6 := 32#64, x8 := sp + 0x1260#64, x19 := sretPtr, x20 := ssPtr, x21 := hdrPtr, x22 := epoch, x24 := esPtr, x25 := BitVec.ofNat 64 hdrCap, x26 := sp + 0x1260#64, x27 := 64#64, x29 := rb0.sp - 0x60#64 } := by
    cases rb5d4; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb5]; clear hrb5
  rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 hdr.length by rw [hhdr_len]]
  have hcall_ec := deps.mlkem_encaps1_ok hdrPtr (sp + 0x1d70#64) esPtr ssPtr (sp + 0x1260#64)
    .full .full hdr rand
  sym_call hcall_ec; have hs1 := simd_call hsimd5 hcs
  rw [hkem]; dsimp only [MlkemEncaps1OutOwn]
  rw [show BitVec.ofNat 64 hdr.length = 64#64 by rw [hhdr_len],
      show sp + 0x1260#64 + 1#64 = sp + 0x1261#64 by bv_omega]
  have hsp0_split : ptsToUninit sp 0x30 =
      (ptsToUninit sp 0x20 ∗ ptsToUninit (sp + 0x20#64) 8 ∗ ptsToUninit (sp + 0x28#64) 8) := by
    conv => lhs; rw [show (0x30 : Nat) = 0x20 + (8 + 8) by decide]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [hsp0_split]
  refine reaches_materialize_pull (sp + 0x20#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x28#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  sym_steps
  have hcall_na := deps.runtime.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  sym_call hcall_na; have hs2 := simd_call hs1 hcs
  sym_steps
  have hcall_al1 := deps.runtime.rust_alloc_ok m pa2 sa2 hrt_ctx hm
  sym_call hcall_al1; have hs3 := simd_call hs2 hcs
  sym_branch hcbz_ct1
  · simp only [beq_iff_eq] at hcbz_ct1
    simp only [hcbz_ct1, ne_eq, not_true_eq_false, false_and]
    exact Reaches.mono_pre (by sep_frame : _ ⊢ ⌜False⌝ ∗ emp) (Reaches.pure_left False.elim)
  · sym_bind_regs rb_al1
    generalize hct1_ptr : rb_al1.x0 = ct1TmpPtr; dsimp only [rb_al1] at hct1_ptr ⊢; clear rb_al1; rw [hct1_ptr]
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜ct1TmpPtr ≠ 0#64 ∧ ct1TmpPtr.toNat % 16 = 0 ∧
        ct1TmpPtr.toNat + 960 ≤ USER_VA_LIMIT ∧ ct1TmpPtr.toNat + 960 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine Reaches.pure_left fun ⟨hct1_ne, _, _, hct1_bnd⟩ => ?_
    sym_steps
    have hor1 : (sp + 0x1260#64) ||| 1#64 = sp + 0x1261#64 := by
      have heven : 2 ^ 1 * ((sp + 0x1260#64).toNat / 2) = (sp + 0x1260#64).toNat := by
        dsimp [sp]; bv_omega
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_or, show (1#64 : BitVec 64).toNat = 1 from rfl, ← heven,
          ← Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide), heven]
      dsimp [sp]; bv_omega
    rw [hor1]
    have hcall_mc1 := ctx_memcpy_ok (onExit := onExit) .full ct1Vec.toList hpl hctx
    sym_call hcall_mc1; have hs4 := simd_call hs3 hcs
    sym_call hcall_na; have hs5 := simd_call hs4 hcs
    sym_bind_regs rb61c
    refine Reaches.mono_pre (by sep_perm)
      (hk rb61c ct1TmpPtr rfl (by dsimp [rb61c]; exact simd_eq hs5)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hct1_ne hct1_bnd)

/-! ## Mid-Arm Cut-Point `HeaderReceivedAt0694` (`0x0694`) & Phase 1 Proof -/

@[expose] def HeaderReceivedAt0694 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (ct1 es secret : List (BitVec 8)) (auth' : Authenticator)
    (enc0 enc1 : PolyEncoder) (chunk : Chunk) : SepProp :=
  let sp := rb0.sp - 0x1f80#64
  let remPhys := mallocPhysCost 960 + B.encodeBytesPhys 960 + B.nextChunkPhys + chainAndEncodePhys
  let remSlots := mallocSlotsCost 960 + B.encodeBytesSlots 960 + B.nextChunkSlots + chainAndEncodeSlots
  ∃ₛ (physCur slotsCur hdrCap secCap : Nat) (hdrPtr esPtr ssPtr ct1TmpPtr infoPtr secPtr : BitVec 64)
     (ssBs infoBs : List (BitVec 8)),
    ⌜rb.sp = sp ∧ rb0.sp.toNat % 16 = 0 ∧ 0x1f80 + calleeStack ≤ rb0.sp.toNat ∧
      SimdCalleeSaved rb0 rb ∧
      rb.x19 = sretPtr ∧ rb.x20 = ssPtr ∧ rb.x21 = hdrPtr ∧ rb.x22 = s.uc.epoch ∧
      rb.x24 = esPtr ∧ rb.x25 = ct1TmpPtr ∧ rb.x26 = sp + 0x1260#64 ∧ rb.x27 = 64#64 ∧
      rb.x28 = infoPtr ∧ rb.x29 = rb0.sp - 0x60#64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧
      s.uc.hdr.length = 64 ∧ ct1.length = 960 ∧ es.length = 2080 ∧ secret.length = 32 ∧
      ssBs.length = 32 ∧ infoBs.length = 41 ∧
      64 ≤ hdrCap ∧ hdrCap < 2 ^ 63 ∧ hdrPtr ≠ 0#64 ∧ hdrPtr.toNat + hdrCap ≤ 2 ^ 64 ∧
      32 ≤ secCap ∧ secCap < 2 ^ 63 ∧ secPtr ≠ 0#64 ∧ secPtr.toNat + secCap ≤ 2 ^ 64 ∧
      esPtr ≠ 0#64 ∧ esPtr.toNat + 2080 ≤ 2 ^ 64 ∧
      ssPtr ≠ 0#64 ∧ ssPtr.toNat + 32 ≤ 2 ^ 64 ∧
      ct1TmpPtr ≠ 0#64 ∧ ct1TmpPtr.toNat + 960 ≤ 2 ^ 64 ∧
      infoPtr ≠ 0#64 ∧ infoPtr.toNat + 41 ≤ 2 ^ 64 ∧
      PolyEncoder.encodeBytes ct1 = .ok (.ok enc0) ∧
      PolyEncoder.nextChunk enc0 = .ok (enc1, chunk) ∧
      remPhys ≤ physCur ∧ remSlots ≤ slotsCur ∧
      physAvail - physNeed ≤ physCur - remPhys ∧
      slotsAvail - slotsNeed ≤ slotsCur - remSlots⌝ ∗
    regsOwn rb ∗ StackBelow sp calleeStack ∗
    ptsToUninit sp 0x20 ∗ ptsToU64 (sp + 0x20#64) .full 64#64 ∗
    ptsToU64 (sp + 0x28#64) .full (BitVec.ofNat 64 hdrCap) ∗
    OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
    OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗
    ptsToUninit (sp + 0xb0#64) (0x9a8 - 0xb0) ∗
    PolyDecoderOwn m.Block (sp + 0x9a8#64) .full s.receiving_ek ∗
    ptsToUninit (sp + 0xb38#64) (0xfd8 - 0xb38) ∗
    ptsToU64 (sp + 0xfd8#64) .full s.uc.epoch ∗
    ptsToUninit (sp + 0xfe0#64) (0x1060 - 0xfe0) ∗
    AuthenticatorOwn m.Block (sp + 0x1060#64) .full auth' ∗
    ptsToUninit (sp + 0x1090#64) (0x1d70 - 0x1090) ∗
    ptsToU64 (sp + 0x1d70#64) .full (BitVec.ofNat 64 secCap) ∗
    ptsToU64 (sp + 0x1d78#64) .full secPtr ∗
    ptsToU64 (sp + 0x1d80#64) .full 32#64 ∗
    ptsToUninit (sp + 0x1d88#64) (0x1f20 - 0x1d88) ∗
    ptsTo hdrPtr .full s.uc.hdr ∗ ptsToUninit (hdrPtr + 64#64) (hdrCap - 64) ∗ m.Block hdrPtr hdrCap ∗
    ptsTo esPtr .full es ∗ m.Block esPtr 2080 ∗
    ptsTo ssPtr .full ssBs ∗ m.Block ssPtr 32 ∗
    ptsTo ct1TmpPtr .full ct1 ∗ m.Block ct1TmpPtr 960 ∗
    ptsTo infoPtr .full infoBs ∗ m.Block infoPtr 41 ∗
    ptsTo secPtr .full secret ∗ ptsToUninit (secPtr + 32#64) (secCap - 32) ∗ m.Block secPtr secCap ∗
    SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗ ptsToUninit sretPtr 0x48 ∗
    RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
    CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
      (spqrSendTapeAfter F K stateBs tape) ∗
    SpqrOnceStorageInv pl ∗
    m.Heap physCur slotsCur

private theorem spqrByteVecOwn_unpack_pos (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) {bs : List (BitVec 8)} {n : Nat} (hlen : bs.length = n) (hn : n ≠ 0) :
    SpqrByteVecOwn block hdrPtr .full bs ⊢
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ n ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
        ptsTo bufPtr .full bs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 n) (cap - n) ∗
        block bufPtr cap := by
  subst hlen; change RustVecU8Own block hdrPtr .full bs ⊢ _
  rw [rustVecU8Own_eq_exists_cap]; dsimp only [RustVecU8CapOwn]
  apply Carbon.sepExists_elim; intro cap; apply Carbon.sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨hhdr, hle, hlt, hne, hbnd⟩
  have hc0 : cap ≠ 0 := by omega
  simp only [hc0, ↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨hhdr, hle, hlt, hne, hbnd⟩ Entails.rfl

set_option maxHeartbeats 300000 in
private theorem header_received_061c_to_067c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (sretPtr hdrPtr esPtr ssPtr ct1TmpPtr epoch : BitVec 64) (pa3 sa3 calleeStack : Nat)
    (rb0 rb61c : MachineRegs) (rand ssVec : List.Vector (BitVec 8) 32) (R_frame : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B)
    (hss_bnd : ssPtr.toNat + 32 ≤ 2 ^ 64)
    (hpa_req : mallocPhysCost 41 + B.hkdfToVecPhys ≤ pa3)
    (hsa_req : mallocSlotsCost 41 + B.hkdfToVecSlots ≤ sa3)
    (hsn_al : m.mallocStackNeed ≤ calleeStack) (hsn_hk : B.hkdfToVecStack ≤ calleeStack)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsp6 : rb61c.sp = rb0.sp - 0x1f80#64) (hs5 : SimdCalleeSaved rb0 rb61c)
    (hx19_6 : rb61c.x19 = sretPtr) (hx20_6 : rb61c.x20 = ssPtr) (hx21_6 : rb61c.x21 = hdrPtr)
    (hx22_6 : rb61c.x22 = epoch) (hx24_6 : rb61c.x24 = esPtr) (hx25_6 : rb61c.x25 = ct1TmpPtr)
    (hx26_6 : rb61c.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx27_6 : rb61c.x27 = 64#64)
    (hx29_6 : rb61c.x29 = rb0.sp - 0x60#64)
    {post : BitVec 64 → SepProp}
    (hk : ∀ (rb67c : MachineRegs) (infoPtr : BitVec 64) (pa5 sa5 : Nat),
      let sp := rb0.sp - 0x1f80#64
      let info := sckaKeyInfoPrefix ++ u64ToBeBytes epoch
      let secret := spqrHkdfWith F (List.replicate 32 0#8) ssVec.toList info 32
      rb67c.sp = sp → SimdCalleeSaved rb0 rb67c →
      rb67c.x19 = sretPtr → rb67c.x20 = ssPtr → rb67c.x21 = hdrPtr → rb67c.x22 = epoch →
      rb67c.x24 = esPtr → rb67c.x25 = ct1TmpPtr → rb67c.x26 = sp + 0x1260#64 →
      rb67c.x27 = 64#64 → rb67c.x28 = infoPtr → rb67c.x29 = rb0.sp - 0x60#64 →
      infoPtr ≠ 0#64 → infoPtr.toNat + 41 ≤ 2 ^ 64 → info.length = 41 →
      pa3 - mallocPhysCost 41 - B.hkdfToVecPhys ≤ pa5 →
      sa3 - mallocSlotsCost 41 - B.hkdfToVecSlots ≤ sa5 →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x067c#64)
        (ctx ∗ regsOwn rb67c ∗ StackBelow sp calleeStack ∗
         SpqrByteVecOwn m.Block (sp + 0x1d70#64) .full secret ∗
         ptsToUninit (sp + 0x1d88#64) 8 ∗ ptsTo ssPtr .full ssVec.toList ∗
         ptsTo infoPtr .full info ∗ m.Block infoPtr 41 ∗
         m.Heap pa5 sa5 ∗ R_frame) post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x061c#64)
      (ctx ∗ regsOwn rb61c ∗ StackBelow sp calleeStack ∗
       ptsTo (sp + 0x1d70#64) .full rand.toList ∗ ptsTo ssPtr .full ssVec.toList ∗
       m.Heap pa3 sa3 ∗ R_frame) post := by
  intro sp
  have hcode := ctx_send_code hctx
  have hro_scka := roData_ptsTo_with_bounds extra.ctx_scka_info
  have hro_cst32 := roData_ptsTo_with_bounds (ctx_cst32_0 hctx)
  refine reaches_ctx_pure (φ := (pl.atomAddr sckaKeyInfoAtom.id).toNat % Nat.max sckaKeyInfoAtom.align 1 = 0 ∧
      (pl.atomAddr sckaKeyInfoAtom.id).toNat + sckaKeyInfoAtom.size ≤ 2 ^ 48)
    (Entails.trans hro_scka (by sep_cancel)) fun ⟨hscka_al, hscka_48⟩ => ?_
  refine reaches_ctx_pure (φ := (pl.atomAddr cst32_off0Atom.id).toNat % Nat.max cst32_off0Atom.align 1 = 0 ∧
      (pl.atomAddr cst32_off0Atom.id).toNat + cst32_off0Atom.size ≤ 2 ^ 48)
    (Entails.trans hro_cst32 (by sep_cancel)) fun ⟨hcst32_al, hcst32_48⟩ => ?_
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven_al2 := hpl.no_veneers spqrSendCoinsAtom.id 0x0624
  have hven_hk := hpl.no_veneers spqrSendCoinsAtom.id 0x0678
  have hrb6 :
      rb61c = { rb61c with sp := sp, x19 := sretPtr, x20 := ssPtr, x21 := hdrPtr, x22 := epoch, x24 := esPtr, x25 := ct1TmpPtr, x26 := sp + 0x1260#64, x27 := 64#64, x29 := rb0.sp - 0x60#64 } := by
    cases rb61c; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb6]; clear hrb6; sym_steps
  have hcall_al2 := deps.runtime.rust_alloc_ok m pa3 sa3 hrt_ctx hm
  sym_call hcall_al2; have hs6 := simd_call hs5 hcs
  sym_branch hcbz_info
  · simp only [beq_iff_eq] at hcbz_info
    simp only [hcbz_info, ne_eq, not_true_eq_false, false_and]
    exact Reaches.mono_pre (by sep_frame : _ ⊢ ⌜False⌝ ∗ emp) (Reaches.pure_left False.elim)
  · sym_bind_regs rb_al2
    generalize hinfo_ptr : rb_al2.x0 = infoPtr; dsimp only [rb_al2] at hinfo_ptr ⊢; clear rb_al2; rw [hinfo_ptr]
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜infoPtr ≠ 0#64 ∧ infoPtr.toNat % 16 = 0 ∧
        infoPtr.toNat + 41 ≤ USER_VA_LIMIT ∧ infoPtr.toNat + 41 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine Reaches.pure_left fun ⟨hinfo_ne, _, _, hinfo_bnd⟩ => ?_
    have hinfo_carve : ptsToUninit infoPtr 41 =
        (ptsToUninit infoPtr 32 ∗ ptsToUninit (infoPtr + 32#64) 1 ∗ ptsToUninit (infoPtr + 33#64) 8) := by
      conv => lhs; rw [show (41 : Nat) = 32 + (1 + 8) by decide]
      repeat rw [ptsToUninit_add (by decide)]
      simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hinfo_carve]
    refine reaches_materialize_pull infoPtr 32 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
    refine reaches_materialize_pull (infoPtr + 32#64) 1 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
    refine reaches_materialize_pull (infoPtr + 33#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
    repeat rw [push_past_ctx_regs]
    apply Carbon.Reaches.with_ctx_ptsTo_discarded
      (Entails.trans hro_scka (pure_sepConj_elim_left fun _ => Entails.rfl))
    sym_steps
    have hscka32 :
        leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice sckaKeyInfoAtom.bytes 0 32) 0) ++
        leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice sckaKeyInfoAtom.bytes 0 32) 16) =
          sckaKeyInfoAtom.bytes.take 32 := by decide
    rw [hscka32, leBytes64_rev64_eq_u64ToBeBytes]
    let info := sckaKeyInfoPrefix ++ u64ToBeBytes epoch
    have hinfo_join :
        (ptsTo infoPtr .full (sckaKeyInfoAtom.bytes.take 32) ∗
         ptsTo (infoPtr + 32#64) .full [0x79#8] ∗
         ptsTo (infoPtr + 33#64) .full (u64ToBeBytes epoch)) =
          ptsTo infoPtr .full info := by
      have hl32 : (sckaKeyInfoAtom.bytes.take 32).length = 32 := by decide
      have hl8 : (u64ToBeBytes epoch).length = 8 := by simp [u64ToBeBytes]
      rw [show info = sckaKeyInfoAtom.bytes.take 32 ++ ([0x79#8] ++ u64ToBeBytes epoch) by
            rw [← List.append_assoc, scka_info_bytes_eq],
          ptsTo_append (by rw [hl32, List.length_append, List.length_singleton, hl8]; omega), hl32,
          ptsTo_append (by rw [List.length_singleton, hl8]; omega), List.length_singleton,
          show infoPtr + 32#64 + BitVec.ofNat 64 1 = infoPtr + 33#64 by rw [BitVec.add_assoc]; rfl]
    sep_rw [Entails.of_eq hinfo_join]
    refine reaches_forget_ptsTo (sp + 0x1d70#64) 32 (by sep_cancel; exact Entails.rfl) rand.toList_length ?_
    have hcarve_1d70 : ptsToUninit (sp + 0x1d70#64) 32 =
        (ptsToUninit (sp + 0x1d70#64) 24 ∗ ptsToUninit (sp + 0x1d88#64) 8) := by
      conv => lhs; rw [show (32 : Nat) = 24 + 8 by decide]
      rw [ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
    rw [hcarve_1d70]
    let pa4 := pa3 - mallocPhysCost 41; let sa4 := sa3 - mallocSlotsCost 41
    have hinfo_len : info.length = 41 := by
      simp [info, sckaKeyInfoPrefix, CryptoVerification.LibsignalSpqrV1.asciiBytes, u64ToBeBytes]
    have hss_len : ssVec.toList.length = 32 := ssVec.2
    repeat rw [push_past_ctx_regs]
    apply Carbon.Reaches.with_ctx_ptsTo_discarded
      (Entails.trans hro_cst32 (pure_sepConj_elim_left fun _ =>
        Entails.of_eq (by rw [cst32_zero_bytes_eq])))
    have hcode_cst :
        (ctx ∗ ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded (List.replicate 32 0#8) ∗
          ptsTo (pl.atomAddr sckaKeyInfoAtom.id) .discarded sckaKeyInfoAtom.bytes) ⊢
          Carbon.ObjLink.CodeAtomLoaded spqrSendCoinsAtom pl :=
      Entails.trans (by sep_cancel) hcode
    have hinfo_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 41#64) = BitVec.ofNat 64 info.length := by
      rw [hinfo_len]; rfl
    have hss_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = BitVec.ofNat 64 ssVec.toList.length := by
      rw [hss_len]; rfl
    have hcall_hk := deps.hkdf_to_vec_ok (pl.atomAddr cst32_off0Atom.id) ssPtr infoPtr
      (sp + 0x1d70#64) .discarded .full .full (List.replicate 32 0#8) ssVec.toList info 32 pa4 sa4 (by decide)
    sym_call hcall_hk; have hs7 := simd_call hs6 hcs
    repeat (first | rw [sepExists_sepConj_left] | rw [sepExists_sepConj_right])
    refine Reaches.exists_left fun pa5 => ?_
    repeat (first | rw [sepExists_sepConj_left] | rw [sepExists_sepConj_right])
    refine Reaches.exists_left fun sa5 => ?_
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜pa4 - B.hkdfToVecPhys ≤ pa5 ∧ sa4 - B.hkdfToVecSlots ≤ sa5⌝ ∗ _) ?_
    refine Reaches.pure_left fun ⟨hpa5, hsa5⟩ => ?_
    have hrep32 : ([0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
        0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] : List (BitVec 8)) =
        List.replicate 32 0#8 := rfl
    rw [hrep32]; sym_bind_regs rb67c
    exact Reaches.mono_pre (by sep_cancel)
      (hk rb67c infoPtr pa5 sa5 rfl (by dsimp [rb67c]; exact simd_eq hs7)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hinfo_ne hinfo_bnd hinfo_len (by dsimp [pa4] at hpa5; exact hpa5) (by dsimp [sa4] at hsa5; exact hsa5))

set_option maxHeartbeats 300000 in
private theorem header_received_067c_to_0694 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (sretPtr hdrPtr esPtr ssPtr ct1TmpPtr infoPtr epoch : BitVec 64)
    (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64)
    (pa5 sa5 calleeStack : Nat) (rb0 rb67c : MachineRegs) (auth : Authenticator)
    (secret : List (BitVec 8)) (R_frame : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hrk_len : auth.rootKey.length = 32) (hsec_len : secret.length = 32)
    (hrk_max : auth.rootKey.length + 32 ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ)
    (hpa_req : B.authUpdatePhys ≤ pa5) (hsa_req : B.authUpdateSlots ≤ sa5)
    (hsn_au : B.authUpdateStack ≤ calleeStack)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsp7 : rb67c.sp = rb0.sp - 0x1f80#64) (hs7 : SimdCalleeSaved rb0 rb67c)
    (hx19_7 : rb67c.x19 = sretPtr) (hx20_7 : rb67c.x20 = ssPtr) (hx21_7 : rb67c.x21 = hdrPtr)
    (hx22_7 : rb67c.x22 = epoch) (hx24_7 : rb67c.x24 = esPtr) (hx25_7 : rb67c.x25 = ct1TmpPtr)
    (hx26_7 : rb67c.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx27_7 : rb67c.x27 = 64#64)
    (hx28_7 : rb67c.x28 = infoPtr) (hx29_7 : rb67c.x29 = rb0.sp - 0x60#64)
    {post : BitVec 64 → SepProp}
    (hk : ∀ (rb694 : MachineRegs) (secCap : Nat) (secPtr : BitVec 64) (pa6 sa6 : Nat),
      let sp := rb0.sp - 0x1f80#64
      rb694.sp = sp → SimdCalleeSaved rb0 rb694 →
      rb694.x19 = sretPtr → rb694.x20 = ssPtr → rb694.x21 = hdrPtr → rb694.x22 = epoch →
      rb694.x24 = esPtr → rb694.x25 = ct1TmpPtr → rb694.x26 = sp + 0x1260#64 →
      rb694.x27 = 64#64 → rb694.x28 = infoPtr → rb694.x29 = rb0.sp - 0x60#64 →
      32 ≤ secCap → secCap < 2 ^ 63 → secPtr ≠ 0#64 → secPtr.toNat + secCap ≤ 2 ^ 64 →
      pa5 - B.authUpdatePhys ≤ pa6 → sa5 - B.authUpdateSlots ≤ sa6 →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0694#64)
        (ctx ∗ regsOwn rb694 ∗ StackBelow sp calleeStack ∗
         AuthenticatorOwn m.Block (sp + 0x1060#64) .full (auth.update F epoch secret) ∗
         ptsToU64 (sp + 0x1d70#64) .full (BitVec.ofNat 64 secCap) ∗
         ptsToU64 (sp + 0x1d78#64) .full secPtr ∗ ptsToU64 (sp + 0x1d80#64) .full 32#64 ∗
         ptsTo secPtr .full secret ∗ ptsToUninit (secPtr + 32#64) (secCap - 32) ∗
         m.Block secPtr secCap ∗ m.Heap pa6 sa6 ∗ R_frame) post) :
    let sp := rb0.sp - 0x1f80#64
    let (a0, a1, a2) := LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers.AuthHdrChunks
      cap0 ptr0 auth.rootKey.length cap1 ptr1 auth.macKey.length
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x067c#64)
      (ctx ∗ regsOwn rb67c ∗ StackBelow sp calleeStack ∗
       ptsTo (sp + 0x1060#64) .full a0 ∗ ptsTo (sp + 0x1070#64) .full a1 ∗
       ptsTo (sp + 0x1080#64) .full a2 ∗
       LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers.AuthHeapOwn m.Block auth cap0 ptr0 cap1 ptr1 ∗
       SpqrByteVecOwn m.Block (sp + 0x1d70#64) .full secret ∗
       m.Heap pa5 sa5 ∗ R_frame) post := by
  intro sp; dsimp only
  have hcode := ctx_send_code hctx
  have hven_au := hpl.no_veneers spqrSendCoinsAtom.id 0x0690
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hrb7 :
      rb67c = { rb67c with sp := sp, x19 := sretPtr, x20 := ssPtr, x21 := hdrPtr, x22 := epoch, x24 := esPtr, x25 := ct1TmpPtr, x26 := sp + 0x1260#64, x27 := 64#64, x28 := infoPtr, x29 := rb0.sp - 0x60#64 } := by
    cases rb67c; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb7]; clear hrb7
  sep_rw [spqrByteVecOwn_unpack_pos m.Block (sp + 0x1d70#64) hsec_len (by decide)]
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun secCap => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun secPtr => ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜(sp + 0x1d70#64).toNat + 24 ≤ 2 ^ 64 ∧ 32 ≤ secCap ∧ secCap < 2 ^ 63 ∧
      secPtr ≠ 0#64 ∧ secPtr.toNat + secCap ≤ 2 ^ 64⌝ ∗ _) ?_
  refine Reaches.pure_left fun ⟨_, hsec_cap_ge, hsec_cap_lt, hsec_ne, hsec_bnd⟩ => ?_
  rw [show sp + 0x1d70#64 + 8#64 = sp + 0x1d78#64 by bv_omega,
      show sp + 0x1d70#64 + 16#64 = sp + 0x1d80#64 by bv_omega,
      show BitVec.ofNat 64 32 = 32#64 from rfl]
  have hauth_1060 := authenticatorOwn_of_chunks m.Block (sp + 0x1060#64) auth
    cap0 ptr0 cap1 ptr1 (by dsimp [sp]; bv_omega)
  dsimp only at hauth_1060
  rw [show sp + 0x1060#64 + 16#64 = sp + 0x1070#64 by bv_omega,
      show sp + 0x1060#64 + 32#64 = sp + 0x1080#64 by bv_omega] at hauth_1060
  sep_rw [hauth_1060]
  sym_steps
  rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 secret.length by rw [hsec_len]]
  have hcall_au := deps.auth_update_ok (sp + 0x1060#64) secPtr .full auth epoch secret pa5 sa5 hrk_len hsec_len
  sym_call hcall_au; have hs8 := simd_call hs7 hcs
  repeat (first | rw [sepExists_sepConj_left] | rw [sepExists_sepConj_right])
  refine Reaches.exists_left fun pa6 => ?_
  repeat (first | rw [sepExists_sepConj_left] | rw [sepExists_sepConj_right])
  refine Reaches.exists_left fun sa6 => ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜pa5 - B.authUpdatePhys ≤ pa6 ∧ sa5 - B.authUpdateSlots ≤ sa6⌝ ∗ _) ?_
  refine Reaches.pure_left fun ⟨hpa6, hsa6⟩ => ?_
  rw [show BitVec.ofNat 64 secret.length = 32#64 by rw [hsec_len]]
  sym_bind_regs rb694; sep_rw [(rfl : ctx = ctx)]
  exact Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel))
    (hk rb694 secCap secPtr pa6 sa6 rfl (by dsimp [rb694]; exact simd_eq hs8)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hsec_cap_ge hsec_cap_lt hsec_ne hsec_bnd hpa6 hsa6)

set_option maxHeartbeats 400000 in
theorem header_received_phase1_to_0694 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
      calleeStack maxZeroReq callocStack : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B)
    (hstate_len : stateBs.length < 2 ^ 30)
    (hmax_zero : 2080 ≤ maxZeroReq)
    (hcalloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec m.Heap m.Block maxZeroReq pa sa callocStack))
    (hstack : headerReceivedArmStack m B callocStack ≤ calleeStack)
    (hbok0 : BOkTight (.headerReceived s))
    {post : BitVec 64 → SepProp}
    (hk : ∀ rbMid (ct1Vec : List.Vector (BitVec 8) 960) (esVec : List.Vector (BitVec 8) 2080)
        (ssVec : List.Vector (BitVec 8) 32) enc0 enc1 chunk,
      let info := sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch
      let secret := spqrHkdfWith F (List.replicate 32 0#8) ssVec.toList info 32
      let auth' := s.uc.auth.update F s.uc.epoch secret
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled
          spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := s.uc.epoch, auth := auth', hdr := s.uc.hdr,
                  es := esVec.toList, ct1 := ct1Vec.toList },
          sending_ct1 := enc1, receiving_ek := s.receiving_ek }
      let sOut : V1Send spqrPolyApi (spqrAuthApi F) :=
        { state := .ct1Sampled s', msg := { epoch := s.uc.epoch, payload := .ct1 chunk },
          key := some { epoch := s.uc.epoch, secret := secret } }
      (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
        sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
          sOut.msg sOut.key sOut.state →
      sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = false →
      BOkTight sOut.state →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0694#64)
        (ctx ∗ HeaderReceivedAt0694 F K m B sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
          calleeStack rb0 rbMid stPb s ct1Vec.toList esVec.toList secret auth' enc0 enc1 chunk) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0524#64)
      (ctx ∗ SendArmEntry pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed
        (headerReceivedArmPhys B + chainAndEncodePhys)
        (headerReceivedArmSlots B + chainAndEncodeSlots)
        calleeStack rb0 rb stPb v1Pb (.headerReceived s) ∗ SpqrOnceStorageInv pl) post := by
  have hcode := ctx_send_code hctx
  unfold SendArmEntry; dsimp only
  rw [sepExists_sepConj_left, sepExists_sepConj_right]; refine Reaches.exists_left fun physMid => ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_right]; refine Reaches.exists_left fun slotsMid => ?_
  simp only [sepConj_assoc]; rw [← sepConj_assoc, sepConj_comm ctx, sepConj_assoc]
  refine Reaches.pure_left fun ⟨hsp_eq, hsp_al, hsp_cap, hsimd0, hx19, _, hx24, _, hx26,
      _, hx29, hsret_al, hsret_bnd, hdec, hinner, hfpb, hterm, hnp,
      harm_p, harm_s, hpa_in, hsa_in⟩ => ?_
  obtain ⟨hhdr_len, hsterm, ct1Vec, esVec, ssVec, enc0, enc1, chunk, hkem, hsec_len,
    henc, hnc, htape_after, hnext_after, hsend_eq, hbok_fn⟩ :=
    headerReceived_send_unpack hterm hdec hinner hfpb hnp
  have hrk_max := headerReceived_rootKey_add32_le_max hstate_len hdec hinner hfpb
  clear hterm hdec hinner hfpb
  unfold headerReceivedArmStack at hstack; simp only [Nat.max_le] at hstack
  have hsn_80 : 80 ≤ calleeStack := hstack.1
  have hsn_cz : Nat.max 48 callocStack ≤ calleeStack := by
    simp only [Nat.max_le]; exact ⟨hstack.2.1.1, hstack.2.1.2⟩
  have hsn_ec : B.mlkemEncaps1Stack ≤ calleeStack := hstack.2.2.1
  have hsn_al : m.mallocStackNeed ≤ calleeStack := hstack.2.2.2.1
  have hsn_hk : B.hkdfToVecStack ≤ calleeStack := hstack.2.2.2.2.1
  have hsn_au : B.authUpdateStack ≤ calleeStack := hstack.2.2.2.2.2.1
  have hven_au := hpl.no_veneers spqrSendCoinsAtom.id 0x0690
  unfold headerReceivedArmPhys at harm_p hpa_in; unfold headerReceivedArmSlots at harm_s hsa_in
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (header_received_to_05d4 F m nextPtr dqTape tape
    physMid slotsMid calleeStack maxZeroReq callocStack rb0 rb s _
    hpl hctx hrt_ctx deps.runtime hmax_zero hcalloc hsp_eq hsp_al hsp_cap hsimd0
    hx24 hx26 hx29 hhdr_len
    (by unfold headerReceivedStuckPhys; omega) (by unfold headerReceivedStuckSlots; omega)
    hsn_80 hsn_cz
    fun rb5d4 esPtr ssPtr hdrPtr hdrCap cap0 ptr0 cap1 ptr1 tail440
      hsp5 hsimd5 hx0_5 hx1_5 hx2_5 hx3_5 hx4_5 hx5_5 hx6_5 hx8_5
      hx19_5 hx20_5 hx21_5 hx22_5 hx24_5 hx25_5 hx26_5 hx27_5 hx29_5
      ha0_len ha1_len ha2_len htail440 hhdr_cap_ge hhdr_cap_lt hhdr_ne hhdr_bnd
      hes_ne hes_bnd hss_ne hss_bnd => ?_)
  dsimp only at *
  set sp := rb0.sp - 0x1f80#64
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  let rand : List.Vector (BitVec 8) 32 := ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩
  let pa2 := physMid - mallocPhysCost 2080 - mallocPhysCost 32
  let sa2 := slotsMid - mallocSlotsCost 2080 - mallocSlotsCost 32
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (header_received_05d4_to_061c F K m B sretPtr hdrPtr esPtr ssPtr hdrCap pa2 sa2 calleeStack
      rb0 rb5d4 s.uc.hdr s.uc.epoch rand ct1Vec esVec ssVec _
      hpl hctx hrt_ctx hm deps hhdr_len hhdr_ne (by omega) hes_ne hes_bnd hss_ne hss_bnd
      hsterm hkem (by dsimp [pa2]; omega) (by dsimp [sa2]; omega) hsn_80 hsn_ec hsn_al
      hsp_al hsp_cap hsp5 hsimd5 hx0_5 hx1_5 hx2_5 hx3_5 hx4_5 hx5_5 hx6_5 hx8_5
      (hx19_5.trans hx19) hx20_5 hx21_5 hx22_5 hx24_5 hx25_5 hx26_5 hx27_5 hx29_5
      fun rb61c ct1TmpPtr hsp6 hs5 hx19_6 hx20_6 hx21_6 hx22_6 hx24_6 hx25_6 hx26_6 hx27_6 hx29_6
        hct1_ne hct1_bnd => ?_)
  let pa3 := pa2 - mallocPhysCost 960
  let sa3 := sa2 - mallocSlotsCost 960
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (header_received_061c_to_067c F K m B sretPtr hdrPtr esPtr ssPtr ct1TmpPtr s.uc.epoch
      pa3 sa3 calleeStack rb0 rb61c rand ssVec _
      hpl hctx hrt_ctx hm deps extra hss_bnd
      (by dsimp [pa3, pa2]; omega) (by dsimp [sa3, sa2]; omega) hsn_al hsn_hk
      hsp_al hsp_cap hsp6 hs5 hx19_6 hx20_6 hx21_6 hx22_6 hx24_6 hx25_6 hx26_6 hx27_6 hx29_6
      fun rb67c infoPtr pa5 sa5 hsp7 hs7 hx19_7 hx20_7 hx21_7 hx22_7 hx24_7 hx25_7 hx26_7
        hx27_7 hx28_7 hx29_7 hinfo_ne hinfo_bnd hinfo_len hpa5 hsa5 => ?_)
  let info := sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch
  let secret := spqrHkdfWith F (List.replicate 32 0#8) ssVec.toList info 32
  have hss_len : ssVec.toList.length = 32 := ssVec.2
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (header_received_067c_to_0694 F K m B sretPtr hdrPtr esPtr ssPtr ct1TmpPtr infoPtr s.uc.epoch
      cap0 ptr0 cap1 ptr1 pa5 sa5 calleeStack rb0 rb67c s.uc.auth secret _
      hpl hctx deps (bokTight_auth_rootKey_len_headerReceived hbok0) hsec_len hrk_max
      (by dsimp [pa3, pa2] at *; omega) (by dsimp [sa3, sa2] at *; omega) hsn_au
      hsp_al hsp_cap hsp7 hs7 hx19_7 hx20_7 hx21_7 hx22_7 hx24_7 hx25_7 hx26_7 hx27_7 hx28_7 hx29_7
      fun rb694 secCap secPtr pa6 sa6 hsp8 hs8 hx19_8 hx20_8 hx21_8 hx22_8 hx24_8 hx25_8 hx26_8
        hx27_8 hx28_8 hx29_8 hsec_cap_ge hsec_cap_lt hsec_ne hsec_bnd hpa6 hsa6 => ?_)
  repeat rw [show rb0.sp - 0x1f80#64 = sp from rfl]
  rw [show ptsTo (sp + 0x20#64) .full (leBytes64 64#64) = ptsToU64 (sp + 0x20#64) .full 64#64 from rfl,
      show ptsTo (sp + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 hdrCap)) =
        ptsToU64 (sp + 0x28#64) .full (BitVec.ofNat 64 hdrCap) from rfl]
  refine reaches_forget_u64 (sp + 0x950#64) (by sep_cancel; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x958#64) 16 (by sep_cancel; exact Entails.rfl) ha0_len ?_
  refine reaches_forget_ptsTo (sp + 0x968#64) 16 (by sep_cancel; exact Entails.rfl) ha1_len ?_
  refine reaches_forget_ptsTo (sp + 0x978#64) 16 (by sep_cancel; exact Entails.rfl) ha2_len ?_
  refine reaches_forget_u64 (sp + 0x988#64) (by sep_cancel; exact Entails.rfl) ?_
  refine reaches_forget_u64 (sp + 0x990#64) (by sep_cancel; exact Entails.rfl) ?_
  refine reaches_forget_u64 (sp + 0x998#64) (by sep_cancel; exact Entails.rfl) ?_
  refine reaches_forget_u64 (sp + 0x9a0#64) (by sep_cancel; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0xb38#64) 440 (by sep_cancel; exact Entails.rfl) htail440 ?_
  refine reaches_forget_ptsTo (sp + 0x1260#64) 1 (by sep_cancel; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (sp + 0x1261#64) 960 (by sep_cancel; exact Entails.rfl) ct1Vec.toList_length ?_
  have hm_b0_9a8 :
      (ptsToUninit (sp + 0xb0#64) (0x950 - 0xb0) ∗ ptsToUninit (sp + 0x950#64) 8 ∗
       ptsToUninit (sp + 0x958#64) 16 ∗ ptsToUninit (sp + 0x968#64) 16 ∗
       ptsToUninit (sp + 0x978#64) 16 ∗ ptsToUninit (sp + 0x988#64) 8 ∗
       ptsToUninit (sp + 0x990#64) 8 ∗ ptsToUninit (sp + 0x998#64) 8 ∗
       ptsToUninit (sp + 0x9a0#64) 8) =
        ptsToUninit (sp + 0xb0#64) (0x9a8 - 0xb0) := by
    symm; conv => lhs; rw [show (0x9a8 - 0xb0 : Nat) = (0x950 - 0xb0) + (8 + (16 + (16 + (16 + (8 + (8 + (8 + 8))))))) by decide]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have hm_b38_fd8 :
      (ptsToUninit (sp + 0xb38#64) 440 ∗ ptsToUninit (sp + 0xcf0#64) (0xfd8 - 0xcf0)) =
        ptsToUninit (sp + 0xb38#64) (0xfd8 - 0xb38) := by
    symm; conv => lhs; rw [show (0xfd8 - 0xb38 : Nat) = 440 + (0xfd8 - 0xcf0) by decide]
    rw [ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
  have hm_1090_1d70 :
      (ptsToUninit (sp + 0x1090#64) (0x1260 - 0x1090) ∗
       ptsToUninit (sp + 0x1260#64) 1 ∗ ptsToUninit (sp + 0x1261#64) 960 ∗
       ptsToUninit (sp + 0x1621#64) (0x1be0 - 0x1621) ∗
       ptsToUninit (sp + 0x1be0#64) 32 ∗
       ptsToUninit (sp + 0x1c00#64) (0x1d70 - 0x1c00)) =
        ptsToUninit (sp + 0x1090#64) (0x1d70 - 0x1090) := by
    symm; conv => lhs; rw [show (0x1d70 - 0x1090 : Nat) = (0x1260 - 0x1090) + (1 + (960 + ((0x1be0 - 0x1621) + (32 + (0x1d70 - 0x1c00))))) by decide]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have hm_1d88_1f20 :
      (ptsToUninit (sp + 0x1d88#64) 8 ∗ ptsToUninit (sp + 0x1d90#64) (0x1f20 - 0x1d90)) =
        ptsToUninit (sp + 0x1d88#64) (0x1f20 - 0x1d88) := by
    symm; conv => lhs; rw [show (0x1f20 - 0x1d88 : Nat) = 8 + (0x1f20 - 0x1d90) by decide]
    rw [ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hm_b0_9a8]
  sep_rw [Entails.of_eq hm_b38_fd8]
  sep_rw [Entails.of_eq hm_1090_1d70]
  sep_rw [Entails.of_eq hm_1d88_1f20]
  rw [← hnext_after nextPtr, ← htape_after]
  refine Reaches.mono_pre ?_ (hk rb694 ct1Vec esVec ssVec enc0 enc1 chunk hsend_eq hnp (hbok_fn hbok0))
  unfold HeaderReceivedAt0694; dsimp only
  sep_rw [(rfl : ctx = ctx)]
  refine sepConj_mono Entails.rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ pa6)
  refine Entails.trans ?_ (sepExists_intro _ sa6)
  refine Entails.trans ?_ (sepExists_intro _ hdrCap)
  refine Entails.trans ?_ (sepExists_intro _ secCap)
  refine Entails.trans ?_ (sepExists_intro _ hdrPtr)
  refine Entails.trans ?_ (sepExists_intro _ esPtr)
  refine Entails.trans ?_ (sepExists_intro _ ssPtr)
  refine Entails.trans ?_ (sepExists_intro _ ct1TmpPtr)
  refine Entails.trans ?_ (sepExists_intro _ infoPtr)
  refine Entails.trans ?_ (sepExists_intro _ secPtr)
  refine Entails.trans ?_ (sepExists_intro _ ssVec.toList)
  refine Entails.trans ?_ (sepExists_intro _ info)
  refine pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨hsp8, hsp_al, hsp_cap, hs8,
    hx19_8, hx20_8, hx21_8, hx22_8, hx24_8, hx25_8, hx26_8, hx27_8, hx28_8, hx29_8,
    hsret_al, hsret_bnd, hhdr_len, ct1Vec.2, esVec.2, hsec_len, hss_len, hinfo_len,
    hhdr_cap_ge, hhdr_cap_lt, hhdr_ne, hhdr_bnd,
    hsec_cap_ge, hsec_cap_lt, hsec_ne, hsec_bnd,
    hes_ne, hes_bnd, hss_ne, hss_bnd, hct1_ne, hct1_bnd, hinfo_ne, hinfo_bnd,
    henc, hnc,
    by dsimp [pa3, pa2] at *; omega,
    by dsimp [sa3, sa2] at *; omega,
    by dsimp [pa3, pa2] at *; omega,
    by dsimp [sa3, sa2] at *; omega⟩

end LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived2
