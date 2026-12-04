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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4

/-!
# `libsignal_cli_ratchet::decrypt_signal` Store Helpers, Optional Drops, & Ok Exit (`Cli.RatchetDecrypt3c`)

Sub-atoms (`0x07bc`, `0x1fa8`, `0x2128`), `dec_set_state_and_remote_ik_from_07bc`, optional `drop_in_place`
helpers (`+0x215c`, `+0x2398`, `+0x2440`), and `dec_store_ok_from_2468` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt3c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk Dfrac CalleeSavedPreserved MachineRegs SepProp SepPersistent StackBelow
  Entails Reaches emp emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim
  regsOwn ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsToUninit_add ptsTo_append)
open Carbon.ObjLink (CodeAtom LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress IdentityKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word SignalProtocolErrorAnyOwn
  RustVecU8Own RustVecVecU8Own RustVecU8SliceOwn IdentityKeyAt PublicKeyAt ProtoSessionData
  SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey RemoteIkResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (sessionStateRemoteIkSpec_frameX16
  sessionStateRemoteIkSpec_frameX30 setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom
  isTrustedIdentitySym StoresTraitVtablesLoaded stores_trait_vtables_of_hrm_ctx noopRetSpec
  noopRetSpec_frameX16 noopRetSpec_frameX30)
open LibsignalBinary.Proofs.Cli.RatchetDefs (decryptSignalAtom)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq ofNat64_toNat
  ofNat64_eq_zero_iff reloc_vecU8 reloc_sessionStructure memcpy_in_hrm)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_forget_vecHdr24
  reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (dropGlueSessionStructureSpec_frameX16
  dropGlueSessionStructureSpec_frameX30 drop_glue_session_structure_atom_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word128 reaches_materialize_uninit
  reaches_blr_call)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64
  reaches_forget_u8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq
  reaches_apply_sub ss_cap_ne_neg1 sessionStructure_peek_cap)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (reaches_clean_ctx)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_atomAddr_self
  checkSubCodeAtom)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (DecSavedRegs SimdV10To15Eq simdV10To15Eq_upd
  simdV10To15Eq_step DecArgSlots DecWakerCtx DecClosureEnv sepImp_mp_swap
  split_ptsTo_word32 readSlice16_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8
  liftDecSymOk liftDecAtomOk reaches_with_decSub reaches_exit_decSub)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt2a (Words36At ptsTo_eq_words36 words36_of_16_4_16
  evalBfiW32 decWin2288Atom decWin2288Atom_ok DecExitPost dec_exit_at_250c)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3a (decWin1e08Atom decWin1e08Atom_ok
  DecSpillSlots reaches_forget_decSpillSlots reaches_forget_decClosureEnv
  DecSpeVecOwn dec_vec_spe_drop_at_1ec4 evalBfiW32_ubfm_lsr8)

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  readSlice16_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8
  sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30
  setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30

/-! ## 1. Sub-Atom Windows (`0x07bc`, `0x1fa8`, `0x2128`) & Vtable/Splitter Helpers -/

@[expose] def decWin07bcAtom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x07bc }, align := 4,
    bytes := [
      0x911843e0#32, 0x913303e1#32, 0x52802b02#32, 0x94000000#32, 0x91020380#32, 0x911843e1#32, 0x94000000#32, 0x92800039#32, 0x140005ba#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0xc, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x18, kind := .call26, target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord17set_session_state" false, addend := 0 }
    ] }

set_option maxRecDepth 200000 in
theorem decWin07bcAtom_ok : checkSubCodeAtom decryptSignalAtom decWin07bcAtom 0x07bc = true := by decide

@[expose] def decWin1fa8Atom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x1fa8 }, align := 4,
    bytes := [
      0x910303e8#32, 0xf940afe9#32, 0x3dc12fe0#32, 0x9107d116#32, 0xb944c3e8#32, 0xb902b3f5#32, 0xb100053f#32, 0x3d8002c0#32, 0xb902c7e8#32, 0x54002c20#32, 0x911843e8#32, 0x91026380#32,
      0x94000000#32, 0x395843e8#32, 0x7100051f#32, 0x54002c20#32, 0x911843e9#32, 0x395847e8#32, 0x3cc02120#32, 0x3cc12121#32, 0x3d8333e0#32, 0x3d8337e1#32, 0x36002ce8#32, 0x910303e8#32,
      0x3dc333e0#32, 0x3dc337e1#32, 0x91082113#32, 0xa952a3e0#32, 0xad000660#32, 0xf94087e1#32, 0xaa1303e2#32, 0x52800023#32, 0xf9401908#32, 0xd63f0100#32, 0xf9017be0#32, 0x911843e8#32,
      0xf9017fe1#32, 0xf9400c29#32, 0x910c03e1#32, 0xd63f0120#32, 0xf9430bf9#32, 0xb1000f3f#32, 0x540006c1#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x30, kind := .call26, target := .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false, addend := 0 }
    ] }

set_option maxRecDepth 200000 in
theorem decWin1fa8Atom_ok : checkSubCodeAtom decryptSignalAtom decWin1fa8Atom 0x1fa8 = true := by decide

@[expose] def decWin2128Atom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x2128 }, align := 4,
    bytes := [
      0xf9417ffa#32, 0x911843ea#32, 0x395863f5#32, 0x3cc0c140#32, 0x39586ff7#32, 0x3cc1c141#32, 0xb9463fe9#32, 0xf9400348#32, 0x78409158#32, 0xf9417bf4#32, 0x3d8147e0#32, 0x3d814be1#32,
      0xb90533e9#32, 0xb4000068#32, 0xaa1403e0#32, 0xd63f0100#32, 0xf9400741#32, 0xb4000081#32, 0xf9400b42#32, 0xaa1403e0#32, 0x94000000#32, 0xb1000b3f#32, 0x54000241#32, 0x36000335#32,
      0xa952a3e0#32, 0xaa1303e2#32, 0xf94087e1#32, 0xf9401508#32, 0xd63f0100#32, 0xf9017be0#32, 0x911843e8#32, 0xf9017fe1#32, 0xf9400c29#32, 0x910c03e1#32, 0xd63f0120#32, 0xf9430bf9#32,
      0xb1000f3f#32, 0x54000d81#32, 0x528000a8#32, 0x17ffffa5#32, 0x3dc147e0#32, 0x3dc14be1#32, 0x2a174314#32, 0xb94533e8#32, 0x3d816be0#32, 0x3d816fe1#32, 0xb905c3e8#32, 0x1400003a#32,
      0x90000008#32, 0xf9400108#32, 0xf100051f#32, 0x540004a9#32, 0x910303e8#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x50, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xc0, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0xc4, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }
    ] }

set_option maxRecDepth 200000 in
theorem decWin2128Atom_ok : checkSubCodeAtom decryptSignalAtom decWin2128Atom 0x2128 = true := by decide

theorem vt_slot_is_trusted_id {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x30#64) .discarded (pl.symAddr isTrustedIdentitySym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx hctx)
    (by dsimp only [StoresTraitVtablesLoaded]
        exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem decSub_ret_eq (pl : LinkPlacement) (subAtom : CodeAtom) (startOff nextLocal nextFull : Nat)
    (h : startOff + nextLocal = nextFull := by decide) :
    (shiftAtomPl pl decryptSignalAtom.id subAtom.id startOff).atomAddr subAtom.id + BitVec.ofNat 64 nextLocal =
      pl.atomAddr decryptSignalAtom.id + BitVec.ofNat 64 nextFull := by
  subst h; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem decArgSlots_u64 (spF : BitVec 64) (pl : LinkPlacement)
    (smPtr remotePtr localPtr sessPtr idPtr : BitVec 64) :
    DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr =
      (ptsTo (spF + 0xc0#64) .full (leBytes64 smPtr ++ leBytes64 remotePtr) ∗
        ptsTo (spF + 0xd0#64) .full (leBytes64 localPtr ++ leBytes64 sessPtr) ∗
        ptsTo (spF + 0xe0#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 idPtr) ∗
        ptsTo (spF + 0xf0#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 (spF + 0xe8f#64)) ∗
        ptsToU64 (spF + 0x100#64) .full smPtr ∗ ptsToU64 (spF + 0x108#64) .full remotePtr ∗
        ptsToU64 (spF + 0x110#64) .full localPtr ∗ ptsToU64 (spF + 0x118#64) .full sessPtr ∗
        ptsToU64 (spF + 0x120#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
        ptsToU64 (spF + 0x128#64) .full idPtr ∗
        ptsToU64 (spF + 0x130#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
        ptsToU64 (spF + 0x138#64) .full (spF + 0xe8f#64)) := by
  dsimp only [DecArgSlots]
  rw [← ptsToU64_pair_eq (spF + 0x100#64), ← ptsToU64_pair_eq (spF + 0x110#64),
      ← ptsToU64_pair_eq (spF + 0x120#64), ← ptsToU64_pair_eq (spF + 0x130#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem reaches_forget_words36 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 36) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ Words36At p bs ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 36 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; rw [← ptsTo_eq_words36 p hl]
  exact reaches_forget_ptsTo_len p (bs := bs) 36 hl Entails.rfl hk

/-! ## 2. `set_session_state`, `Vec<SPE>` Drop, & `remote_identity_key` (`+0x07bc -> +0x201c`) -/

section
attribute [local irreducible] RustVecU8Own RustVecVecU8Own SessionStructureOwn OptSessionStructureOwn

set_option maxHeartbeats 400000 in
theorem dec_set_state_and_remote_ik_from_07bc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    {rb0 rb : MachineRegs} {spF : BitVec 64} {rem pa sa : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64} {msgVer32 : BitVec 32}
    {sd sd'' : ProtoSessionData} {pt : List (BitVec 8)} {remoteIk : IdentityKey}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ LibsignalBinary.Proofs.Runtime.Spec.RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 3856 ≤ 2 ^ 64)
    (hrem : max (160 + m.freeStackNeed) pops.callStack ≤ rem)
    (hrik_ne : ¬ sd''.remoteIdentityPublic.isEmpty)
    (hrik_dec : decodeIdentityKey sd''.remoteIdentityPublic = .ok remoteIk)
    (hrik_63 : sd''.remoteIdentityPublic.length < 2 ^ 63)
    (hsp : rb.sp = spF) (hx27 : rb.x27 = sretPtr) (hx28 : rb.x28 = spF + 0xc0#64)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ rOut : MachineRegs, rOut.sp = spF → rOut.x0 = idPtr →
      rOut.x8 = pl.atomAddr identityStoreVtAtom.id → rOut.x19 = spF + 0x2c8#64 →
      rOut.x22 = spF + 0x2b4#64 → rOut.x27 = sretPtr → rOut.x28 = spF + 0xc0#64 →
      SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x201c#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
          ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
          RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
          SessionStructureOwn m.Block (spF + 0x158#64) .full sd'' ∗
          RustVecU8Own m.Block (spF + 0x2b0#64) .full pt ∗
          IdentityKeyAt (spF + 0x2c8#64) .full remoteIk ∗
          ptsToUninit (spF + 0x2e8#64) 0x18 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
          ptsToUninit (spF + 0x320#64) 0xb80 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x07bc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        DecSpillSlots spF sretPtr localPtr smPtr msgVer32 ∗
        DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
        OptSessionStructureOwn m.Block (spF + 0x158#64) .full (some sd) ∗
        ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x1b0 ∗ PollReadyVecResultOwn m.Block (spF + 0x4d0#64) (some pt) ∗
        ptsToUninit (spF + 0x500#64) 0xd0 ∗ DecClosureEnv spF smPtr remotePtr ∗
        DecSpeVecOwn m.Block spF false ∗ ptsToUninit (spF + 0x610#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xcc0#64) .full sd'' ∗ ptsToUninit (spF + 0xe18#64) 0x88 ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  have _ : 160 + m.freeStackNeed ≤ rem := by omega
  have _ : pops.callStack ≤ rem := by omega
  have _ : m.freeStackNeed ≤ rem := by omega
  refine reaches_forget_decSpillSlots spF sretPtr localPtr smPtr msgVer32 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_decClosureEnv spF smPtr remotePtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x500#64) 0xd0 0x28 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have h610_sp : ptsToUninit (spF + 0x610#64) 0x6b0 =
      (ptsToUninit (spF + 0x610#64) 344 ∗ ptsToUninit (spF + 0x768#64) 0x558) := by
    rw [ptsToUninit_add (m := 344) (n := 0x558) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h610_sp]
  sep_rw [reloc_sessionStructure m.Block .full sd'' (spF + 0xcc0#64) (spF + 0x610#64) (by bv_omega)]
  sym_open_inv as ⟨raw344, hraw344⟩
  have hrec_in : (RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
      OptSessionStructureOwn m.Block (spF + 0x158#64) .full (some sd)) ⊢
      SessionRecordRawOwn m.Block (spF + 0x140#64) .full [] (some sd) := by
    dsimp only [SessionRecordRawOwn]
    rw [pure_eq_emp (by bv_omega : (spF + 0x140#64).toNat + 368 ≤ 2 ^ 64), emp_sepConj,
        show (spF + 0x140#64) + 0x18#64 = spF + 0x158#64 by bv_omega]
    exact Entails.rfl
  refine reaches_apply_sub hrec_in (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_decSub decWin07bcAtom 0x07bc 0x000 hpl hctx decWin07bcAtom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin07bcAtom.id 0x0c; have _ := hven decWin07bcAtom.id 0x18
  have _ := hsp_al
  have hr0 : rb = { rb with sp := spF, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases rb; dsimp only at hsp hx27 hx28 ⊢; rw [hsp, hx27, hx28]
  rw [hr0]; sym_steps 3
  have _ : raw344.length < 2 ^ 63 := by omega
  have _ : (spF + 0x610#64).toNat + raw344.length ≤ 2 ^ 64 := by rw [hraw344]; bv_omega
  have _ : (spF + 0xcc0#64).toNat + raw344.length ≤ 2 ^ 64 := by rw [hraw344]; bv_omega
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 344#64) = BitVec.ofNat 64 raw344.length by rw [hraw344]; decide]
  sym_call (liftDecSymOk decWin07bcAtom 0x07bc (memcpy_in_hrm .full raw344 hpl hctx))
  have hcs1 := ‹CalleeSavedPreserved _ _›
  have hs1 := simdV10To15Eq_step hsimd hcs1
  sep_rw [sepImp_mp_swap (ptsTo (spF + 0x610#64) .full raw344) (SessionStructureOwn m.Block (spF + 0x610#64) .full sd'')]
  refine reaches_forget_ptsTo_len (spF + 0xcc0#64) 344 hraw344 (by sep_frame; exact Entails.rfl) ?_
  sym_steps 2; rw [show spF + BitVec.ofNat 64 (192 + 128) = spF + 0x140#64 by bv_omega]
  sym_call (liftDecSymOk decWin07bcAtom 0x07bc
    (hproto.session_record_set_state_ok (spF + 0x140#64) (spF + 0x610#64) [] (some sd) sd'' pa sa))
  have hcs2 := ‹CalleeSavedPreserved _ _›
  have hs2 := simdV10To15Eq_step hs1 hcs2
  sym_steps 2; exit_dec_sub pl ctx 0x1ec4#64; sym_bind_regs _r1ec4
  dsimp only [SessionRecordRawOwn]; sym_open_inv as ⟨_⟩
  rw [show (spF + 0x140#64) + 0x18#64 = spF + 0x158#64 by bv_omega]
  have hsd_out : OptSessionStructureOwn m.Block (spF + 0x158#64) .full (some sd'') =
      SessionStructureOwn m.Block (spF + 0x158#64) .full sd'' := by delta OptSessionStructureOwn; rfl
  rw [hsd_out]
  refine reaches_merge_uninit (spF + 0x610#64) 344 0x558 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x610#64) 0x6b0 344 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x610#64) 0x808 0x88 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl)
    (dec_vec_spe_drop_at_1ec4 m hpl hctx hrt hm hsp_al (by omega) rfl (simdV10To15Eq_upd hs2)
      fun r1f88 f_sp f_25 f_27 f_28 hs3 => ?_)
  have hx25_1f88 : r1f88.x25 = resultOkNeg2Word := f_25
  have hx27_1f88 : r1f88.x27 = sretPtr := by rw [f_27]
  have hx28_1f88 : r1f88.x28 = spF + 0xc0#64 := by rw [f_28]
  dsimp only [PollReadyVecResultOwn]; sym_open_inv as ⟨tail16, _, htail16⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [reloc_vecU8 m.Block .full pt (spF + 0x4d8#64) (spF + 0x2b0#64) (by bv_omega)]
  sym_open_inv as ⟨bsPt24, hbsPt24⟩
  have hpt_sp : ptsTo (spF + 0x4d8#64) .full bsPt24 =
      (ptsToU32 (spF + 0x4d8#64) .full (word32OfBytesLE bsPt24 0) ∗
        ptsToU128 (spF + 0x4dc#64) .full (word128OfBytesLE (bsPt24.drop 4) 0) ∗
        ptsToU32 (spF + 0x4ec#64) .full (word32OfBytesLE (bsPt24.drop 20) 0)) := by
    rw [split_ptsTo_word32 (spF + 0x4d8#64) (n := 20) hbsPt24,
        split_ptsTo_word128 ((spF + 0x4d8#64) + 4#64) (n := 4) (by simp [hbsPt24]),
        split_ptsTo_word32 (((spF + 0x4d8#64) + 4#64) + 16#64) (n := 0) (by simp [hbsPt24]),
        show List.drop 4 (List.drop 16 (List.drop 4 bsPt24)) = [] by simp [hbsPt24], Carbon.ptsTo_nil, sepConj_emp]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  have h320_sp : ptsToUninit (spF + 0x320#64) 0x1b0 =
      (ptsToUninit (spF + 0x320#64) 0x190 ∗ ptsToUninit (spF + 0x4b0#64) 16 ∗
        ptsToUninit (spF + 0x4c0#64) 4 ∗ ptsToUninit (spF + 0x4c4#64) 12) := by
    rw [ptsToUninit_add (m := 0x190) (n := 0x20) (by decide),
        ptsToUninit_add (addr := (spF + 0x320#64) + 0x190#64) (m := 16) (n := 16) (by decide),
        ptsToUninit_add (addr := ((spF + 0x320#64) + 0x190#64) + 16#64) (m := 4) (n := 12) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h2b0_sp : ptsToUninit (spF + 0x2b0#64) 0x50 =
      (ptsToUninit (spF + 0x2b0#64) 4 ∗ ptsToUninit (spF + 0x2b4#64) 16 ∗
        ptsToUninit (spF + 0x2c4#64) 4 ∗ ptsToUninit (spF + 0x2c8#64) 32 ∗ ptsToUninit (spF + 0x2e8#64) 0x18) := by
    rw [ptsToUninit_add (m := 4) (n := 0x4c) (by decide),
        ptsToUninit_add (addr := (spF + 0x2b0#64) + 4#64) (m := 16) (n := 0x3c) (by decide),
        ptsToUninit_add (addr := ((spF + 0x2b0#64) + 4#64) + 16#64) (m := 4) (n := 0x38) (by decide),
        ptsToUninit_add (addr := (((spF + 0x2b0#64) + 4#64) + 16#64) + 4#64) (m := 32) (n := 0x18) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h610_rik : ptsToUninit (spF + 0x610#64) 0x890 =
      (ptsToUninit (spF + 0x610#64) 56 ∗ ptsToUninit (spF + 0x648#64) 0x678 ∗
        ptsToUninit (spF + 0xcc0#64) 16 ∗ ptsToUninit (spF + 0xcd0#64) 16 ∗ ptsToUninit (spF + 0xce0#64) 0x1c0) := by
    rw [ptsToUninit_add (m := 56) (n := 0x858) (by decide),
        ptsToUninit_add (addr := (spF + 0x610#64) + 56#64) (m := 0x678) (n := 0x1e0) (by decide),
        ptsToUninit_add (addr := ((spF + 0x610#64) + 56#64) + 0x678#64) (m := 16) (n := 0x1d0) (by decide),
        ptsToUninit_add (addr := (((spF + 0x610#64) + 56#64) + 0x678#64) + 16#64) (m := 16) (n := 0x1c0) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hpt_sp, h320_sp, h2b0_sp, h610_rik]
  refine reaches_with_decSub decWin1e08Atom 0x1e08 0x180 hpl hctx decWin1e08Atom_ok rfl fun hsubE _ => ?_
  have _ := hsubE
  have hr1 : r1f88 = { r1f88 with sp := spF, x25 := resultOkNeg2Word, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases r1f88; dsimp only at f_sp hx25_1f88 hx27_1f88 hx28_1f88 ⊢; rw [f_sp, hx25_1f88, hx27_1f88, hx28_1f88]
  rw [hr1]; sym_steps 7; sym_branch _hneg2; exit_dec_sub pl ctx 0x1fa8#64
  sep_rw [sessionStructure_peek_cap (block := m.Block) (spF + 0x158#64) sd'']
  sym_open_inv as ⟨ssCap, ssRest, hss63⟩
  refine reaches_with_decSub decWin1fa8Atom 0x1fa8 0x000 hpl hctx decWin1fa8Atom_ok rfl fun hsubF hvenF => ?_
  have _ := hsubF; have _ := hvenF decWin1fa8Atom.id 0x30
  sym_steps 9; sym_branch hss_neg1
  · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp hss_neg1))
  · sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x158#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest)
      (SessionStructureOwn m.Block (spF + 0x158#64) .full sd'')]
    sym_steps 2
    rw [show spF + BitVec.ofNat 64 (192 + 152) = spF + 0x158#64 by bv_omega]
    have _ : (spF + 0x610#64).toNat % 8 = 0 := by bv_omega
    have _ : (spF + 0x610#64).toNat + 56 ≤ 2 ^ 64 := by bv_omega
    have _ := hrik_63
    sym_call (liftDecSymOk decWin1fa8Atom 0x1fa8
      (hproto.session_state_remote_ik_ok (spF + 0x610#64) (spF + 0x158#64) .full sd''))
    have hs4 := simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_upd hs3)) ‹CalleeSavedPreserved _ _›
    rw [hrik_dec]; change _ ∧ _ at *
    dsimp only [Except.map, RemoteIkResultOwn, IdentityKeyAt, PublicKeyAt]
    sym_open_inv as ⟨pad22, _, hpad22, _⟩
    have h612_sp : ptsTo (spF + 0x612#64) .full remoteIk.publicKey.bytes.toList =
        (ptsToU128 (spF + 0x612#64) .full (word128OfBytesLE remoteIk.publicKey.bytes.toList 0) ∗
          ptsToU128 (spF + 0x622#64) .full (word128OfBytesLE (remoteIk.publicKey.bytes.toList.drop 16) 0)) := by
      rw [split_ptsTo_word128 (spF + 0x612#64) (n := 16) (by simp),
          split_ptsTo_word128 ((spF + 0x612#64) + 16#64) (n := 0) (by simp),
          show (remoteIk.publicKey.bytes.toList.drop 16).drop 16 = [] by simp,
          Carbon.ptsTo_nil, sepConj_emp]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [show (spF + 0x610#64) + 1#64 = spF + 0x611#64 by bv_omega,
        show (spF + 0x610#64) + 2#64 = spF + 0x612#64 by bv_omega,
        show (spF + 0x610#64) + 0x22#64 = spF + 0x632#64 by bv_omega, h612_sp]
    rw [decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x128#64) idPtr (pl.atomAddr identityStoreVtAtom.id))]
    sym_steps 2; sym_branch _herr0; sym_steps 6; sym_branch _htbz1; sym_steps 6
    exit_dec_sub pl ctx 0x201c#64; sym_bind_regs rOut
    rw [← ptsToU128_pair_eq (spF + 0x2c8#64), ← ptsToU64_pair_eq (spF + 0x128#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hpt_pack : (ptsTo (spF + 0x2b0#64) .full (leBytes32 (word32OfBytesLE bsPt24 0)) ∗
        ptsTo (spF + 0x2b4#64) .full (leBytes128 (word128OfBytesLE (bsPt24.drop 4) 0)) ∗
        ptsTo (spF + 0x2c4#64) .full (leBytes32 (word32OfBytesLE (bsPt24.drop 20) 0)) ∗
        (ptsTo (spF + 0x2b0#64) .full bsPt24 -∗ RustVecU8Own m.Block (spF + 0x2b0#64) .full pt)) ⊢
        RustVecU8Own m.Block (spF + 0x2b0#64) .full pt := by
      have hp : ptsTo (spF + 0x2b0#64) .full bsPt24 =
          (ptsTo (spF + 0x2b0#64) .full (leBytes32 (word32OfBytesLE bsPt24 0)) ∗
            ptsTo (spF + 0x2b4#64) .full (leBytes128 (word128OfBytesLE (bsPt24.drop 4) 0)) ∗
            ptsTo (spF + 0x2c4#64) .full (leBytes32 (word32OfBytesLE (bsPt24.drop 20) 0))) := by
        rw [split_ptsTo_word32 (spF + 0x2b0#64) (n := 20) hbsPt24,
            split_ptsTo_word128 ((spF + 0x2b0#64) + 4#64) (n := 4) (by simp [hbsPt24]),
            split_ptsTo_word32 (((spF + 0x2b0#64) + 4#64) + 16#64) (n := 0) (by simp [hbsPt24]),
            show List.drop 4 (List.drop 16 (List.drop 4 bsPt24)) = [] by simp [hbsPt24], Carbon.ptsTo_nil, sepConj_emp]
        simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; rfl
      rw [← sepConj_assoc, ← sepConj_assoc, sepConj_assoc (ptsTo (spF + 0x2b0#64) _ _), ← hp]
      exact sepImp_mp_swap _ _
    have hrik_pack : (ptsToU128 (spF + 0x2c8#64) .full (word128OfBytesLE remoteIk.publicKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0x2d8#64) .full (word128OfBytesLE (remoteIk.publicKey.bytes.toList.drop 16) 0)) ⊢
        IdentityKeyAt (spF + 0x2c8#64) .full remoteIk := by
      dsimp only [IdentityKeyAt, PublicKeyAt]
      rw [pure_eq_emp (by bv_omega : (spF + 0x2c8#64).toNat + 32 ≤ 2 ^ 64), emp_sepConj,
          split_ptsTo_word128 (spF + 0x2c8#64) (n := 16) (by simp),
          split_ptsTo_word128 ((spF + 0x2c8#64) + 16#64) (n := 0) (by simp),
          show (remoteIk.publicKey.bytes.toList.drop 16).drop 16 = [] by simp,
          Carbon.ptsTo_nil, sepConj_emp]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    refine reaches_apply_sub hpt_pack (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub hrik_pack (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x4b0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x4c0#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x4d0#64) resultOkNeg2Word (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x4d8#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x4dc#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x4ec#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x4f0#64) 16 htail16 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u8 (spF + 0x610#64) 0#8 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u8 (spF + 0x611#64) 1#8 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x612#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x622#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x632#64) 22 hpad22 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0xcc0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0xcd0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x190 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x1a0 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x1a4 12 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x1b0 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x1b8 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x1bc 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x1cc 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x1d0 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x1e0 0xf8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x2d8 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x2f0 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x2f1 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x2f2 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x302 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x312 22 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x328 0x678 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x9a0 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x9b0 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x9c0 0x1c0 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have hargs_fold := (decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr).symm
    refine reaches_apply_sub (Entails.of_eq hargs_fold) (by dsimp only [ptsToU64]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_cancel)
      (hk rOut rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs4))

end

/-! ## 3. Optional Future `drop_in_place` Helpers (`+0x215c`, `+0x2398`, `+0x2440`) -/

theorem opt_drop_at_215c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat}
    {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x2168#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x215c#64) P post := by
  refine Reaches.mono_pre hpre ?_
  refine reaches_with_decSub decWin2128Atom 0x2128 0x034 hpl hctx decWin2128Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with x8 := dropFn } := by cases rb; dsimp only at hx8 ⊢; rw [hx8]
  rw [hr]; sym_branch _hdz
  · exit_dec_sub pl ctx 0x2168#64; sym_bind_regs r0; exact hcont r0 (by constructor <;> rfl)
  · sym_steps 1; sym_step; sym_bind_regs rC
    refine reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem)
      (nextPc := pl.atomAddr decryptSignalAtom.id + 0x2168#64) hdrop hsp
      (by dsimp only [rC]; exact decSub_ret_eq pl decWin2128Atom 0x2128 0x040 0x2168) (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_cancel)
      fun rb' hcs => Reaches.mono_pre
        (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; exact Entails.rfl)
        (hcont rb' (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs))

theorem opt_drop_at_2398 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat}
    {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x23a4#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x2398#64) P post := by
  refine Reaches.mono_pre hpre ?_
  refine reaches_with_decSub decWin2288Atom 0x2288 0x110 hpl hctx decWin2288Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with x8 := dropFn } := by cases rb; dsimp only at hx8 ⊢; rw [hx8]
  rw [hr]; sym_branch _hdz
  · exit_dec_sub pl ctx 0x23a4#64; sym_bind_regs r0; exact hcont r0 (by constructor <;> rfl)
  · sym_steps 1; sym_step; sym_bind_regs rC
    refine reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem)
      (nextPc := pl.atomAddr decryptSignalAtom.id + 0x23a4#64) hdrop hsp
      (by dsimp only [rC]; exact decSub_ret_eq pl decWin2288Atom 0x2288 0x11c 0x23a4) (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_cancel)
      fun rb' hcs => Reaches.mono_pre
        (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; exact Entails.rfl)
        (hcont rb' (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs))

theorem opt_drop_at_2440 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat}
    {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x244c#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x2440#64) P post := by
  refine Reaches.mono_pre hpre ?_
  refine reaches_with_decSub decWin2288Atom 0x2288 0x1b8 hpl hctx decWin2288Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with x8 := dropFn } := by cases rb; dsimp only at hx8 ⊢; rw [hx8]
  rw [hr]; sym_branch _hdz
  · exit_dec_sub pl ctx 0x244c#64; sym_bind_regs r0; exact hcont r0 (by constructor <;> rfl)
  · sym_steps 1; sym_step; sym_bind_regs rC
    refine reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem)
      (nextPc := pl.atomAddr decryptSignalAtom.id + 0x244c#64) hdrop hsp
      (by dsimp only [rC]; exact decSub_ret_eq pl decWin2288Atom 0x2288 0x1c4 0x244c) (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_cancel)
      fun rb' hcs => Reaches.mono_pre
        (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; exact Entails.rfl)
        (hcont rb' (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs))

/-! ## 4. `store_session` Ok Epilogue (`+0x2468 -> +0x250c`) & `save_identity + store_session` (`+0x2188`) -/

section
attribute [local irreducible] SessionStructureOwn SignalProtocolErrorAnyOwn

set_option maxHeartbeats 400000 in
theorem dec_store_ok_from_2468 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {sd'' : ProtoSessionData} {pt : List (BitVec 8)} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ LibsignalBinary.Proofs.Runtime.Spec.RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 3856#64) (hx22 : rb.x22 = (rb0.sp - 3856#64) + 0x2b4#64)
    (hx27 : rb.x27 = sretPtr) (hx28 : rb.x28 = (rb0.sp - 3856#64) + 0xc0#64)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x2468#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x158#64) .full sd'' ∗
        RustVecU8Own m.Block (spF + 0x2b0#64) .full pt ∗
        ptsToUninit (spF + 0x2c8#64) 0x38 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0xb80 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; have _ := hrem
  have h320_sp : ptsToUninit (spF + 0x320#64) 0xb80 =
      (ptsToUninit (spF + 0x320#64) 32 ∗ ptsToUninit (spF + 0x340#64) 4 ∗
        ptsToUninit (spF + 0x344#64) 0x25c ∗ ptsToUninit (spF + 0x5a0#64) 16 ∗
        ptsToUninit (spF + 0x5b0#64) 4 ∗ ptsToUninit (spF + 0x5b4#64) 16 ∗ ptsToUninit (spF + 0x5c4#64) 0x8dc) := by
    rw [ptsToUninit_add (m := 32) (n := 0xb60) (by decide),
        ptsToUninit_add (addr := (spF + 0x320#64) + 32#64) (m := 4) (n := 0xb5c) (by decide),
        ptsToUninit_add (addr := ((spF + 0x320#64) + 32#64) + 4#64) (m := 0x25c) (n := 0x900) (by decide),
        ptsToUninit_add (addr := (((spF + 0x320#64) + 32#64) + 4#64) + 0x25c#64) (m := 16) (n := 0x8f0) (by decide),
        ptsToUninit_add (addr := ((((spF + 0x320#64) + 32#64) + 4#64) + 0x25c#64) + 16#64) (m := 4) (n := 0x8ec) (by decide),
        ptsToUninit_add (addr := (((((spF + 0x320#64) + 32#64) + 4#64) + 0x25c#64) + 16#64) + 4#64) (m := 16) (n := 0x8dc) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h320_sp]
  refine reaches_materialize_uninit (spF + 0x5b4#64) 16 (by sep_frame; exact Entails.rfl) fun pad16 hpad16 => ?_
  sep_rw [reloc_vecU8 m.Block .full pt (spF + 0x2b0#64) (sretPtr + 8#64) (by bv_omega)]
  sym_open_inv as ⟨bsPt24, hbsPt24⟩
  have hpt_sp : ptsTo (spF + 0x2b0#64) .full bsPt24 =
      (ptsToU32 (spF + 0x2b0#64) .full (word32OfBytesLE bsPt24 0) ∗
        ptsToU128 (spF + 0x2b4#64) .full (word128OfBytesLE (bsPt24.drop 4) 0) ∗
        ptsToU32 (spF + 0x2c4#64) .full (word32OfBytesLE (bsPt24.drop 20) 0)) := by
    rw [split_ptsTo_word32 (spF + 0x2b0#64) (n := 20) hbsPt24,
        split_ptsTo_word128 ((spF + 0x2b0#64) + 4#64) (n := 4) (by simp [hbsPt24]),
        split_ptsTo_word32 (((spF + 0x2b0#64) + 4#64) + 16#64) (n := 0) (by simp [hbsPt24]),
        show List.drop 4 (List.drop 16 (List.drop 4 bsPt24)) = [] by simp [hbsPt24], Carbon.ptsTo_nil, sepConj_emp]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  rw [hpt_sp]
  sep_rw [sessionStructure_peek_cap (block := m.Block) (spF + 0x158#64) sd'']
  sym_open_inv as ⟨ssCap, ssRest, hss63⟩
  dsimp only [RustVecVecU8Own, RustVecU8SliceOwn]
  sym_open_inv as ⟨prevCap, prevBuf, _, _, hpv63, hpv24, hpvNe, _, _⟩
  simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero]
  rw [show (spF + 0x140#64) + 16#64 = (spF + 0x140#64) + 8#64 + 8#64 by bv_omega]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq ((spF + 0x140#64) + 8#64) prevBuf 0#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  let bs40 := bsPt24 ++ pad16
  have hl40 : bs40.length = 40 := by simp [bs40, hbsPt24, hpad16]
  have hw0_32 : word32OfBytesLE bs40 0 = word32OfBytesLE bsPt24 0 := by
    have hle : leBytes32 (word32OfBytesLE bs40 0) = leBytes32 (word32OfBytesLE bsPt24 0) := by
      rw [Carbon.Pure.leBytes32_word32OfBytesLE (by simp [hl40]), Carbon.Pure.leBytes32_word32OfBytesLE (by simp [hbsPt24])]
      simp [bs40, List.take_append_of_le_length (by simp [hbsPt24] : 4 ≤ bsPt24.length)]
    simpa [Carbon.Pure.word32OfBytesLE_leBytes32] using congrArg (fun l => word32OfBytesLE l 0) hle
  have h24f0 : ∀ rF : MachineRegs, rF.sp = spF → rF.x21 = (word32OfBytesLE bsPt24 0).zeroExtend 64 →
      rF.x27 = sretPtr → SimdV10To15Eq rb0 rF →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x24f0#64)
        (ctx ∗ regsOwn rF ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
          ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
          ptsToUninit (spF + 0x140#64) 0x1c0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
          ptsToUninit (spF + 0x320#64) 32 ∗ ptsToUninit (spF + 0x340#64) 4 ∗
          ptsToUninit (spF + 0x344#64) 0x25c ∗ Words36At (spF + 0x5a0#64) (bs40.drop 4) ∗
          ptsToUninit (spF + 0x5c4#64) 0x8dc ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
          (ptsTo (sretPtr + 8#64) .full bsPt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗
          m.Heap pa sa ∗ Frame)
        (DecExitPost rb0 rem Out) := by
    intro rF s_sp s_21 s_27 hsF
    dsimp only [Words36At]
    refine reaches_with_decSub decWin2288Atom 0x2288 0x268 hpl hctx decWin2288Atom_ok rfl fun hsubF _ => ?_
    have _ := hsubF
    have hrF : rF = { rF with sp := spF, x21 := (word32OfBytesLE bsPt24 0).zeroExtend 64, x27 := sretPtr } := by
      cases rF; dsimp only at s_sp s_21 s_27 ⊢; rw [s_sp, s_21, s_27]
    rw [hrF]; sym_steps 7; exit_dec_sub pl ctx 0x250c#64; sym_bind_regs rEnd
    rw [← ptsToU128_pair_eq (spF + 0x320#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_forget_words36 (spF + 0x5a0#64) (bs := bs40.drop 4) (by simp [hl40])
      (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x344#64) 0x25c 36 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x344#64) 0x280 0x8dc (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have hbfi : evalBfiW32 rEnd.x21 rEnd.x20 = word32OfBytesLE bs40 0 := by
      rw [hw0_32]; refine evalBfiW32_ubfm_lsr8 (word32OfBytesLE bsPt24 0) rfl ?_
      dsimp only [rEnd]; rw [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ite_eq_left rfl]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h24 : 8 + i < 32
      · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi,
          show i < 64 by omega, show 8 + i < 64 by omega, decide_true, Bool.true_and]
      · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi,
          show i < 64 by omega, show 8 + i < 64 by omega,
          BitVec.getLsbD_of_ge (word32OfBytesLE bsPt24 0) (8 + i) (by omega),
          decide_true, Bool.true_and]
    have hpack_ok : (ptsToU64 sretPtr .full rEnd.x25 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗
        ((ptsTo (sretPtr + 8#64) .full bsPt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗ m.Heap pa sa ∗ Frame) ⊢ Out := by
      refine Entails.trans ?_ hwand
      have hx25 : rEnd.x25 = resultOkNeg2Word := rfl
      have hs40 : ptsTo (sretPtr + 8#64) .full bs40 =
          (ptsTo (sretPtr + 8#64) .full bsPt24 ∗ ptsTo (sretPtr + 32#64) .full pad16) := by
        dsimp only [bs40]; rw [ptsTo_append (dq := .full) (by simp [hbsPt24, hpad16]), show BitVec.ofNat 64 bsPt24.length = 24#64 by simp [hbsPt24]]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hx25, hs40]
      have hpr : (ptsToU64 sretPtr .full resultOkNeg2Word ∗ ptsTo (sretPtr + 8#64) .full bsPt24 ∗
          (ptsTo (sretPtr + 8#64) .full bsPt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗
          ptsTo (sretPtr + 32#64) .full pad16) ⊢ PollReadyVecResultOwn m.Block sretPtr (some pt) := by
        dsimp only [PollReadyVecResultOwn]; refine Entails.trans ?_ (sepExists_intro _ pad16)
        rw [pure_eq_emp ⟨hsret_48, hpad16⟩, emp_sepConj]
        exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 sretPtr .full resultOkNeg2Word ∗
          (ptsTo (sretPtr + 8#64) .full bsPt24 ∗ (ptsTo (sretPtr + 8#64) .full bsPt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt)) ∗
          ptsTo (sretPtr + 32#64) .full pad16)
          (sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp_swap (ptsTo (sretPtr + 8#64) .full bsPt24) (RustVecU8Own m.Block (sretPtr + 8#64) .full pt))))
      refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 sretPtr .full resultOkNeg2Word ∗ ptsTo (sretPtr + 8#64) .full bsPt24 ∗
        (ptsTo (sretPtr + 8#64) .full bsPt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗
        ptsTo (sretPtr + 32#64) .full pad16) ∗ (m.Heap pa sa ∗ Frame)) ?_
      exact Entails.trans (sepConj_mono_left _ hpr) (by sep_perm)
    exact Reaches.mono_pre (by dsimp only [Words36At, ptsToU32, ptsToU128, spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]; sep_perm)
      (dec_exit_at_250c (rb := rEnd) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (Frame := (ptsTo (sretPtr + 8#64) .full bsPt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗ m.Heap pa sa ∗ Frame)
        hpl hctx hsp0 hf_le hsret_al hsret_48 hl40 rfl rfl hbfi (simdV10To15Eq_upd hsF) hpack_ok)
  refine reaches_with_decSub decWin2288Atom 0x2288 0x1e0 hpl hctx decWin2288Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin2288Atom.id 0x204; have _ := hven decWin2288Atom.id 0x264
  have hr : rb = { rb with sp := spF, x22 := spF + 0x2b4#64, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases rb; dsimp only at hsp hx22 hx27 hx28 ⊢; rw [hsp, hx22, hx27, hx28]
  rw [hr]; sym_steps 7; sym_branch hss_neg1
  · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp hss_neg1))
  · sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x158#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest)
      (SessionStructureOwn m.Block (spF + 0x158#64) .full sd'')]
    sym_steps 1; rw [show spF + BitVec.ofNat 64 (192 + 152) = spF + 0x158#64 by bv_omega]
    sym_call (liftDecAtomOk decWin2288Atom 0x2288 (drop_glue_session_structure_atom_ok m (spF + 0x158#64) sd'' pa sa hpl hctx hrt hm))
    have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) ‹CalleeSavedPreserved _ _›
    have hw36_5a0 : (ptsTo (spF + 0x5a0#64) .full (leBytes128 (word128OfBytesLE (bsPt24.drop 4) 0)) ∗
        ptsTo (spF + 0x5b0#64) .full (leBytes32 (word32OfBytesLE (bsPt24.drop 20) 0)) ∗
        ptsTo (spF + 0x5b4#64) .full pad16) = Words36At (spF + 0x5a0#64) (bs40.drop 4) := by
      have hd4 : bs40.drop 4 = bsPt24.drop 4 ++ pad16 := by
        dsimp only [bs40]; exact List.drop_append_of_le_length (by simp [hbsPt24])
      have hp16 : ptsTo (spF + 0x5b4#64) .full pad16 = ptsToU128 (spF + 0x5b4#64) .full (word128OfBytesLE ((bs40.drop 4).drop 20) 0) := by
        have hd20 : (bs40.drop 4).drop 20 = pad16 := by rw [hd4, List.drop_append_of_le_length (by simp [hbsPt24])]; simp [hbsPt24]
        dsimp only [ptsToU128]; rw [hd20, Carbon.Pure.leBytes128_word128OfBytesLE (by simp [hpad16]), List.drop_zero, List.take_of_length_le (by simp [hpad16])]
      have hw0 : word128OfBytesLE (bsPt24.drop 4) 0 = word128OfBytesLE (bs40.drop 4) 0 := by
        have hle : leBytes128 (word128OfBytesLE (bsPt24.drop 4) 0) = leBytes128 (word128OfBytesLE (bs40.drop 4) 0) := by
          rw [hd4, Carbon.Pure.leBytes128_word128OfBytesLE (by simp [hbsPt24]), Carbon.Pure.leBytes128_word128OfBytesLE (by simp [hbsPt24, hpad16])]
          simp [List.take_append_of_le_length (by simp [hbsPt24] : 16 ≤ (bsPt24.drop 4).length)]
        simpa [Carbon.Pure.word128OfBytesLE_leBytes128] using congrArg (fun l => word128OfBytesLE l 0) hle
      have hw16 : word32OfBytesLE (bsPt24.drop 20) 0 = word32OfBytesLE ((bs40.drop 4).drop 16) 0 := by
        have hle : leBytes32 (word32OfBytesLE (bsPt24.drop 20) 0) = leBytes32 (word32OfBytesLE ((bs40.drop 4).drop 16) 0) := by
          rw [hd4, List.drop_append_of_le_length (by simp [hbsPt24]), List.drop_drop]
          simp only [Nat.reduceAdd]
          rw [Carbon.Pure.leBytes32_word32OfBytesLE (by simp [hbsPt24]), Carbon.Pure.leBytes32_word32OfBytesLE (by simp [hbsPt24, hpad16])]
          simp [List.take_append_of_le_length (by simp [hbsPt24] : 4 ≤ (bsPt24.drop 20).length)]
        simpa [Carbon.Pure.word32OfBytesLE_leBytes32] using congrArg (fun l => word32OfBytesLE l 0) hle
      dsimp only [ptsToU128] at hp16; rw [hp16, hw0, hw16]
      simpa only [ptsToU32, ptsToU128, BitVec.add_assoc, BitVec.reduceAdd] using words36_of_16_4_16 (spF + 0x5a0#64) (bs := bs40.drop 4) (by simp [hl40])
    refine reaches_apply_sub (Entails.of_eq hw36_5a0) (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x2b4#64) (bs := leBytes128 (word128OfBytesLE (bsPt24.drop 4) 0)) 16 rfl (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x2b0#64) (bs := leBytes32 (word32OfBytesLE bsPt24 0)) 4 rfl (by dsimp (config := { failIfUnchanged := false }) only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x2c4#64) (bs := leBytes32 (word32OfBytesLE (bsPt24.drop 20) 0)) 4 rfl (by sep_frame; exact Entails.rfl) ?_
    sym_steps 1; sym_branch _hpv_len0; sym_steps 1; sym_branch hpv0
    · exit_dec_sub pl ctx 0x24f0#64; sym_bind_regs rF
      have hc0 : prevCap = 0 := (ofNat64_eq_zero_iff (n := prevCap) (by omega)).mp hpv0
      subst hc0; simp only [↓reduceIte]
      rw [← ptsToU64_pair_eq (spF + 0x148#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_forget_vecHdr24 (spF + 0x140#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x140#64) 24 344 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x140#64) 368 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x140#64) 372 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x140#64) 388 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x140#64) 392 0x38 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_cancel) (h24f0 rF rfl rfl rfl (simdV10To15Eq_upd hs1))
    · have hc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hpv0
      simp only [hc_ne, ↓reduceIte, emp_sepConj]; have _ := hpvNe
      have hmul24 : ((BitVec.ofNat 64 prevCap + (BitVec.ofNat 64 prevCap <<< 1)) <<< 3) = BitVec.ofNat 64 (24 * prevCap) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, ofNat64_toNat (n := prevCap) (by omega), ofNat64_toNat (n := 24 * prevCap) (by omega)]; omega
      sym_steps 4; rw [hmul24]
      sym_call (liftDecSymOk decWin2288Atom 0x2288 (dealloc_no_refund_in_hrm_ctx m prevBuf (24 * prevCap) pa sa hpl hrt hm))
      have hs2 := simdV10To15Eq_step (simdV10To15Eq_upd hs1) ‹CalleeSavedPreserved _ _›
      exit_dec_sub pl ctx 0x24f0#64; sym_bind_regs rF
      rw [← ptsToU64_pair_eq (spF + 0x148#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_forget_vecHdr24 (spF + 0x140#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x140#64) 24 344 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x140#64) 368 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x140#64) 372 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x140#64) 388 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x140#64) 392 0x38 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_cancel) (h24f0 rF rfl rfl rfl (simdV10To15Eq_upd hs2))

end

end LibsignalBinary.Proofs.Cli.RatchetDecrypt3c
