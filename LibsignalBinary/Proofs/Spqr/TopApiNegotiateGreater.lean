/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateGreaterTail
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateGreaterMid

/-!
# SPQR v1.6.0 `spqr::recv` `Ordering::Greater` Entry (`TopApiNegotiateGreater`)

Verifies the `Ordering::Greater` (`msg.version > current_version`) entry block (`+0x1f0 .. +0x258`,
`+0x87c .. +0x88c`) of **Export 32** (`spqr::recv`), dispatching `pre.chain = none` to
`recv_greater_at_844` and `pre.chain = some cpb` through `Chain::from_pb` into `recv_greater_at_25c`
or `recv_greater_at_95c`, in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiNegotiateGreater

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj sepConj_assoc sepConj_mono_left
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Chain
  VersionNegotiationPB V1State
  MsgPreamble PqRatchetStatePB SpqrApiResult
  spqrDeps spqrHkdfWith
  msgPreamble decodeState chainFrom recv
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn
  ChainPBOwn OptChainPBOwn ChainOwn
  SpqrErrorOwn ChainResultOwn reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptPqRatchetInnerPBOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  ptsTo_split_16 bytes_eq_leBytes64
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  spqrRecvAtom RecvResultOwn
)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (
  SimdD8To15Eq
)
open LibsignalBinary.Proofs.Spqr.InitApiInner (
  split_uninit_off simd_stepN
)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (
  RecvFrameSavedOwn
  chainFromPbSpec_frameX16 chainFromPbSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvStackNeed recvPhysNeed recvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (
  RecvEnv RecvRelocFacts OptVnWordOwn
  RecvAt418 RecvAt9f4
)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase (
  recvScratch160_eq
  bring_to_front reaches_forget_front
  reaches_spF_props spF_off_ok reaches_unpack_exists_4th
  reaches_clamp_budget2_4th
  chainOwn_word0_front
  ptsTo_80_chain_split
)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateGreaterTail (
  recv_eq_greater recvBranchCost_eq_greater recv_greater_at_95c
  recvFrameSavedOwn_eq sn_bounds_neg pack_recvFrameSavedOwn
  reaches_reloc_any reaches_entails_4th reaches_forget_4th reaches_merge_uninit_4th
)

open LibsignalBinary.Proofs.Spqr.TopApiNegotiateGreaterMid (
  recv_greater_at_25c recv_greater_at_844
)

private theorem reaches_pull_pure_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {S R : SepProp} (P : Prop) {post : BitVec 64 → SepProp}
    (hperm : S ⊢ ⌜P⌝ ∗ R) (hk : P → Reaches onExit pc R post) :
    Reaches onExit pc S post :=
  Reaches.mono_pre hperm (Reaches.pure_left hk)

private theorem reaches_front1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {S R : SepProp} (A : SepProp) {post : BitVec 64 → SepProp}
    (hperm : S ⊢ A ∗ R) (hk : Reaches onExit pc (A ∗ R) post) :
    Reaches onExit pc S post :=
  Reaches.mono_pre hperm hk

private theorem reaches_front3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {S R : SepProp} (A B C : SepProp) {post : BitVec 64 → SepProp}
    (hperm : S ⊢ A ∗ B ∗ C ∗ R) (hk : Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc S post :=
  Reaches.mono_pre hperm hk

private theorem recvPhysNeed_eq_greater {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (d : SpqrTopApiDeps F K onExit pl ctx m)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble} {pre : PqRatchetStatePB V1State}
    {vn : VersionNegotiationPB} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn) (hinner : pre.inner = some pb)
    (hmin : ¬ (mp.version < vn.minVersion.truncate 8)) (hgt : mp.version > 1#8) :
    recvPhysNeed d stateBs msgBs = d.decodePhys stateBs +
      ((match pre.chain with
        | some cpb => d.chainFromPbPhys cpb
        | none => match CryptoVerification.LibsignalSpqrV1.Direction.fromI32? vn.direction, vn.chainParams with
          | some dir, some cp => d.chainNewPhys vn.authKey dir cp | _, _ => 0) +
       match chainFrom (spqrHkdfWith F) pre.chain (some vn) with
       | .error _ => 0
       | .ok ch0 => d.chainRecvKeyPhys ch0 0#64 mp.index +
         match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
         | .error _ => 0
         | .ok (ch1, _) => d.chainIntoPbPhys ch1 +
           d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) :=
  recvBranchCost_eq_greater F K d.decodePhys d.encPhys d.initInnerPhys d.msgDeserPhys
    d.statesFromPbPhys d.statesRecvPhys d.statesIntoPbPhys d.chainFromPbPhys
    d.chainNewPhys d.chainFromPhys d.chainIntoPbPhys d.chainAddEpochPhys d.chainRecvKeyPhys
    hmp hdec hvn hinner hmin hgt

private theorem recvSlotsNeed_eq_greater {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (d : SpqrTopApiDeps F K onExit pl ctx m)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble} {pre : PqRatchetStatePB V1State}
    {vn : VersionNegotiationPB} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn) (hinner : pre.inner = some pb)
    (hmin : ¬ (mp.version < vn.minVersion.truncate 8)) (hgt : mp.version > 1#8) :
    recvSlotsNeed d stateBs msgBs = d.decodeSlots stateBs +
      ((match pre.chain with
        | some cpb => d.chainFromPbSlots cpb
        | none => match CryptoVerification.LibsignalSpqrV1.Direction.fromI32? vn.direction, vn.chainParams with
          | some dir, some cp => d.chainNewSlots vn.authKey dir cp | _, _ => 0) +
       match chainFrom (spqrHkdfWith F) pre.chain (some vn) with
       | .error _ => 0
       | .ok ch0 => d.chainRecvKeySlots ch0 0#64 mp.index +
         match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
         | .error _ => 0
         | .ok (ch1, _) => d.chainIntoPbSlots ch1 +
           d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) :=
  recvBranchCost_eq_greater F K d.decodeSlots d.encSlots d.initInnerSlots d.msgDeserSlots
    d.statesFromPbSlots d.statesRecvSlots d.statesIntoPbSlots d.chainFromPbSlots
    d.chainNewSlots d.chainFromSlots d.chainIntoPbSlots d.chainAddEpochSlots d.chainRecvKeySlots
    hmp hdec hvn hinner hmin hgt

attribute [local irreducible]
  recvPhysNeed recvSlotsNeed recvStackNeed RecvFrameSavedOwn RecvResultOwn recv
  OptVnWordOwn ChainOwn OptPqRatchetInnerPBOwn

attribute [local simp]
  chainFromPbSpec_frameX16 chainFromPbSpec_frameX30

set_option maxHeartbeats 400000 in
theorem recv_greater_at_1f0 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d)
    (hrel : RecvRelocFacts F m.Block)
    (h418 : ∀ cur pa sa, RecvAt418 e cur pa sa)
    (h9f4 : ∀ cur preVn preInner pa sa, RecvAt9f4 e cur preVn preInner pa sa)
    (cur : MachineRegs) (mp : MsgPreamble)
    (pre : PqRatchetStatePB V1State) (vn : VersionNegotiationPB) (pb : V1State)
    (pa sa : Nat)
    (hsp : cur.sp = e.spF) (hx29 : cur.x29 = e.fp)
    (hx19 : cur.x19 = e.sretPtr)
    (hx21 : cur.x21.truncate 32 = mp.index)
    (hx27 : cur.x27 = e.spF + 0x790#64)
    (hx28 : cur.x28 = e.spF + 0x2c0#64)
    (hsimd : SimdD8To15Eq e.rb cur)
    (hmp : msgPreamble e.msgBs = .ok mp)
    (hdec : decodeState (spqrDeps F K) e.stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn)
    (hinner : pre.inner = some pb)
    (hmin : ¬ (mp.version < vn.minVersion.truncate 8))
    (hgt : mp.version > 1#8)
    (hpa_max : pa ≤ MAX_MALLOC_REQ)
    (hpa_dec : e.physAvail - d.decodePhys e.stateBs ≤ pa)
    (hsa_dec : e.slotsAvail - d.decodeSlots e.stateBs ≤ sa) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x1f0#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        OptVnWordOwn m.Block e.spF cur.x20 (some vn) ∗
        OptChainPBOwn m.Block (e.spF + 0x30#64) .full pre.chain ∗
        OptPqRatchetInnerPBOwn m.Block (e.spF + 0x80#64) .full (some (.v1 pb)) ∗
        ptsToUninit (e.spF + 0x160#64) (0x1320 - 0x160) ∗
        ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  have hcode := e.hcode
  have hven_208 := e.hpl.ven_0x208
  have hrecv_eq := recv_eq_greater F K hmp hdec hvn hinner hmin hgt
  have hphys_eq := recvPhysNeed_eq_greater d hmp hdec hvn hinner hmin hgt
  have hslots_eq := recvSlotsNeed_eq_greater d hmp hdec hvn hinner hmin hgt
  have hphys_tot := e.hphys
  have hslots_tot := e.hslots
  refine reaches_spF_props e fun h16 hal hbnd => ?_
  obtain ⟨h30_nz, h30_al, h30_bnd⟩ := spF_off_ok 0x30 0x50 h16 hal hbnd
  obtain ⟨h790_nz, h790_al, h790_bnd58⟩ := spF_off_ok 0x790 0x58 h16 hal hbnd
  have h798_bnd24 := (spF_off_ok 0x798 24 h16 hal hbnd).2.2
  have hb58_bnd24 := (spF_off_ok 0xb58 24 h16 hal hbnd).2.2
  have hb50_bnd58 := (spF_off_ok 0xb50 0x58 h16 hal hbnd).2.2
  let cur1 : MachineRegs := { cur with sp := e.spF, x29 := e.fp, x19 := e.sretPtr,
                                        x27 := e.spF + 0x790#64, x28 := e.spF + 0x2c0#64 }
  have hcur_rw : cur = cur1 := by
    dsimp only [cur1]; cases cur; dsimp only at hsp hx29 hx19 hx27 hx28
    subst hsp hx29 hx19 hx27 hx28; rfl
  conv in regsOwn _ => rw [hcur_rw]
  cases hch : pre.chain with
  | none =>
    rw [hch] at hrecv_eq hphys_eq hslots_eq
    change _ = d.decodePhys e.stateBs + ((match CryptoVerification.LibsignalSpqrV1.Direction.fromI32? vn.direction, vn.chainParams with
      | some dir, some cp => d.chainNewPhys vn.authKey dir cp | _, _ => 0) + _) at hphys_eq
    change _ = d.decodeSlots e.stateBs + ((match CryptoVerification.LibsignalSpqrV1.Direction.fromI32? vn.direction, vn.chainParams with
      | some dir, some cp => d.chainNewSlots vn.authKey dir cp | _, _ => 0) + _) at hslots_eq
    sep_rw [bring_to_front (OptChainPBOwn m.Block (e.spF + 0x30#64) .full none)]
    unfold OptChainPBOwn; dsimp only
    rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro tail72
    simp only [sepConj_assoc]
    refine Reaches.pure_left fun ⟨_, htail72⟩ => ?_
    have ha38 : (e.spF + 0x30#64) + 8#64 = e.spF + 0x38#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha38]; unfold ptsToU64 vecNoneNicheWord
    sym_steps to 0x844
    sep_rw [bring_to_front (ptsTo (e.spF + 0x30#64) .full (leBytes64 (-1#64)))]
    refine reaches_forget_front ?_
    sep_rw [bring_to_front (ptsTo (e.spF + 0x38#64) .full tail72)]
    refine reaches_forget_front ?_
    rw [htail72]
    have m30 := (split_uninit_off e.spF 0x30#64 0x38#64 8 72 0x50).symm
    sep_rw [Entails.of_eq m30]
    sym_bind_regs rbCur
    have hs_cur : SimdD8To15Eq e.rb rbCur :=
      ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
       hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
    have hp_need : ((match CryptoVerification.LibsignalSpqrV1.Direction.fromI32? vn.direction, vn.chainParams with
        | some dir, some cp => d.chainNewPhys vn.authKey dir cp | _, _ => 0) +
       match chainFrom (spqrHkdfWith F) none (some vn) with
       | .error _ => 0
       | .ok ch0 => d.chainRecvKeyPhys ch0 0#64 mp.index +
         match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
         | .error _ => 0
         | .ok (ch1, _) => d.chainIntoPbPhys ch1 +
           d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) ≤ pa ∧
      e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
        pa - ((match CryptoVerification.LibsignalSpqrV1.Direction.fromI32? vn.direction, vn.chainParams with
          | some dir, some cp => d.chainNewPhys vn.authKey dir cp | _, _ => 0) +
         match chainFrom (spqrHkdfWith F) none (some vn) with
         | .error _ => 0
         | .ok ch0 => d.chainRecvKeyPhys ch0 0#64 mp.index +
           match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
           | .error _ => 0
           | .ok (ch1, _) => d.chainIntoPbPhys ch1 +
             d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) := by
      cases hd : CryptoVerification.LibsignalSpqrV1.Direction.fromI32? vn.direction <;>
      cases hcp : vn.chainParams <;> rw [hd, hcp] at hphys_eq
      · change _ = d.decodePhys e.stateBs + (0 + _) at hphys_eq; change 0 + _ ≤ pa ∧ _ ≤ pa - (0 + _); omega
      · change _ = d.decodePhys e.stateBs + (0 + _) at hphys_eq; change 0 + _ ≤ pa ∧ _ ≤ pa - (0 + _); omega
      · change _ = d.decodePhys e.stateBs + (0 + _) at hphys_eq; change 0 + _ ≤ pa ∧ _ ≤ pa - (0 + _); omega
      · rename_i dir cp
        change _ = d.decodePhys e.stateBs + (d.chainNewPhys vn.authKey dir cp + _) at hphys_eq
        change d.chainNewPhys vn.authKey dir cp + _ ≤ pa ∧ _ ≤ pa - (d.chainNewPhys vn.authKey dir cp + _); omega
    have hs_need : ((match CryptoVerification.LibsignalSpqrV1.Direction.fromI32? vn.direction, vn.chainParams with
        | some dir, some cp => d.chainNewSlots vn.authKey dir cp | _, _ => 0) +
       match chainFrom (spqrHkdfWith F) none (some vn) with
       | .error _ => 0
       | .ok ch0 => d.chainRecvKeySlots ch0 0#64 mp.index +
         match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
         | .error _ => 0
         | .ok (ch1, _) => d.chainIntoPbSlots ch1 +
           d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) ≤ sa ∧
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
        sa - ((match CryptoVerification.LibsignalSpqrV1.Direction.fromI32? vn.direction, vn.chainParams with
          | some dir, some cp => d.chainNewSlots vn.authKey dir cp | _, _ => 0) +
         match chainFrom (spqrHkdfWith F) none (some vn) with
         | .error _ => 0
         | .ok ch0 => d.chainRecvKeySlots ch0 0#64 mp.index +
           match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
           | .error _ => 0
           | .ok (ch1, _) => d.chainIntoPbSlots ch1 +
             d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) := by
      cases hd : CryptoVerification.LibsignalSpqrV1.Direction.fromI32? vn.direction <;>
      cases hcp : vn.chainParams <;> rw [hd, hcp] at hslots_eq
      · change _ = d.decodeSlots e.stateBs + (0 + _) at hslots_eq; change 0 + _ ≤ sa ∧ _ ≤ sa - (0 + _); omega
      · change _ = d.decodeSlots e.stateBs + (0 + _) at hslots_eq; change 0 + _ ≤ sa ∧ _ ≤ sa - (0 + _); omega
      · change _ = d.decodeSlots e.stateBs + (0 + _) at hslots_eq; change 0 + _ ≤ sa ∧ _ ≤ sa - (0 + _); omega
      · rename_i dir cp
        change _ = d.decodeSlots e.stateBs + (d.chainNewSlots vn.authKey dir cp + _) at hslots_eq
        change d.chainNewSlots vn.authKey dir cp + _ ≤ sa ∧ _ ≤ sa - (d.chainNewSlots vn.authKey dir cp + _); omega
    refine Reaches.mono_pre (by sep_perm)
      (recv_greater_at_844 m d e hrel h418 h9f4 rbCur mp vn pb pa sa
        rfl rfl rfl hx21 rfl rfl hs_cur hrecv_eq hpa_max
        hp_need.1 hs_need.1 hp_need.2 hs_need.2)
  | some cpb =>
    rw [hch] at hrecv_eq hphys_eq hslots_eq
    change _ = d.decodePhys e.stateBs + (d.chainFromPbPhys cpb + _) at hphys_eq
    change _ = d.decodeSlots e.stateBs + (d.chainFromPbSlots cpb + _) at hslots_eq
    have hcf_eq : chainFrom (spqrHkdfWith F) (some cpb) (some vn) = Chain.fromPb cpb := rfl
    rw [hcf_eq] at hrecv_eq hphys_eq hslots_eq
    sep_rw [bring_to_front (OptChainPBOwn m.Block (e.spF + 0x30#64) .full (some cpb))]
    unfold OptChainPBOwn ChainPBOwn; dsimp only
    rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro cap
    rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro bufPtr
    simp only [sepConj_assoc]
    refine Reaches.pure_left fun ⟨hcpb_bnd, hlen, hcap112, hnz, hbuf_al, hbuf_bnd⟩ => ?_
    have hcap_add_ne : BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by
      have hcap_lt : cap < 2 ^ 63 := by omega
      have hto : (BitVec.ofNat 64 cap).toNat = cap := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      intro hz
      have hm1 : BitVec.ofNat 64 cap = -1#64 := by bv_omega
      rw [hm1] at hto; simp at hto; omega
    have hcap_add_beq : (BitVec.ofNat 64 cap + 1#64 == 0#64) = false := beq_false_of_ne hcap_add_ne
    obtain ⟨_s0, _s1, _s2, _s3, _s4, _s5, hsn_fpb, _s7, _s8, _s9, _s10, _s11, _s12, _s13⟩ :=
      sn_bounds_neg d
    rw [recvScratch160_eq e.spF,
        split_uninit_off e.spF 0x790#64 0x7e8#64 0x58 0x108 0x160,
        recvFrameSavedOwn_eq]
    unfold ptsToU64
    dsimp only [cur1, RecvEnv.spF] at hal h30_nz h30_al h30_bnd h790_nz h790_al h790_bnd58 h798_bnd24 hb58_bnd24 hb50_bnd58 hcpb_bnd ⊢
    let cur1s : MachineRegs := { cur with sp := e.rb.sp - 0x1380#64, x29 := e.fp, x19 := e.sretPtr,
                                           x27 := (e.rb.sp - 0x1380#64) + 0x790#64, x28 := (e.rb.sp - 0x1380#64) + 0x2c0#64 }
    refine reaches_front3 emp (regsOwn cur1s) (StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380))
      (by sep_frame; exact Entails.rfl) ?_
    rw [emp_sepConj]; try simp only [sepConj_assoc]
    sym_steps
    have hpack_cpb :
        (ptsTo ((e.rb.sp - 0x1380#64) + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
         ptsTo ((e.rb.sp - 0x1380#64) + 0x30#64 + 8#64) .full (leBytes64 bufPtr) ∗
         ptsTo ((e.rb.sp - 0x1380#64) + 0x30#64 + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 cpb.links.length)) ∗
         (if cap = 0 then Carbon.emp
          else LibsignalBinary.Proofs.Spqr.Defs.ChainEpochPBSliceOwn m.Block bufPtr .full cpb.links ∗
            (if True then
               ptsToUninit (bufPtr + BitVec.ofNat 64 (cpb.links.length * 112))
                 ((cap - cpb.links.length) * 112) ∗
               m.Block bufPtr (cap * 112)
             else Carbon.emp)) ∗
         SpqrByteVecOwn m.Block ((e.rb.sp - 0x1380#64) + 0x30#64 + 0x18#64) .full cpb.nextRoot ∗
         ptsTo ((e.rb.sp - 0x1380#64) + 0x30#64 + 0x30#64) .full (leBytes64 cpb.currentEpoch) ∗
         ptsTo ((e.rb.sp - 0x1380#64) + 0x30#64 + 0x38#64) .full (leBytes64 cpb.sendEpoch) ∗
         LibsignalBinary.Proofs.Spqr.Defs.OptChainParamsPBOwn ((e.rb.sp - 0x1380#64) + 0x30#64 + 0x40#64) .full cpb.params ∗
         Carbon.ptsToU32 ((e.rb.sp - 0x1380#64) + 0x30#64 + 0x4c#64) .full cpb.direction) ⊢
        ChainPBOwn m.Block ((e.rb.sp - 0x1380#64) + 0x30#64) .full cpb := by
      unfold ChainPBOwn ptsToU64; simp only [↓reduceIte]
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      exact pure_sepConj_intro_left ⟨hcpb_bnd, hlen, hcap112, hnz, hbuf_al, hbuf_bnd⟩ Entails.rfl
    sym_bind_regs rPreFpb
    refine reaches_front3 emp (regsOwn rPreFpb) (StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380))
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hpack_cpb ?_
    rw [emp_sepConj]
    have hphys_fpb : d.chainFromPbPhys cpb ≤ pa := by omega
    have hslots_fpb : d.chainFromPbSlots cpb ≤ sa := by omega
    have hfpb_call := d.chain_from_pb_ok (e.spF + 0x30#64) (e.spF + 0x790#64) cpb pa sa
    dsimp only [RecvEnv.spF] at hfpb_call
    sym_call hfpb_call
    have hs1 := simd_stepN (by assumption) hsimd
    refine reaches_clamp_budget2_4th m ?_
    cases hfpb : Chain.fromPb cpb with
    | error err =>
      rw [hfpb] at hrecv_eq hphys_eq hslots_eq
      dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind, ChainResultOwn] at hrecv_eq ⊢
      change _ = d.decodePhys e.stateBs + (d.chainFromPbPhys cpb + 0) at hphys_eq
      change _ = d.decodeSlots e.stateBs + (d.chainFromPbSlots cpb + 0) at hslots_eq
      sym_bind_regs rErr
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]; apply Reaches.exists_left; intro tail56
      simp only [sepConj_assoc]
      refine reaches_pull_pure_any (((e.rb.sp - 0x1380#64) + 0x790#64).toNat + 0x58 ≤ 2 ^ 64 ∧ tail56.length = 56)
        (by sep_frame; exact Entails.rfl) fun ⟨_, htail56⟩ => ?_
      refine reaches_front3 ctx (regsOwn rErr) (StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380))
        (by sep_frame; exact Entails.rfl) ?_
      have ha798 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x798#64 := by
        rw [BitVec.add_assoc]; rfl
      have ha7b0 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 0x20#64 = (e.rb.sp - 0x1380#64) + 0x7b0#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [ha798, ha7b0]
      refine reaches_reloc_any (by sep_frame; exact Entails.rfl) (hrel.reloc_err err) h798_bnd24
        fun errBs Herr herr_len herr_rec => ?_
      rw [ptsTo_split_16 ((e.rb.sp - 0x1380#64) + 0x798#64) .full errBs (by omega) (by omega)]
      have ha7a8 : ((e.rb.sp - 0x1380#64) + 0x798#64) + 16#64 = (e.rb.sp - 0x1380#64) + 0x7a8#64 := by
        rw [BitVec.add_assoc]; rfl
      have hd16_eq := bytes_eq_leBytes64 (bs := errBs.drop 16) (by simp [herr_len])
      have hab58 : ((e.rb.sp - 0x1380#64) + 0xb50#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0xb58#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [ha7a8, hd16_eq,
          split_uninit_off (e.rb.sp - 0x1380#64) 0x370#64 0x380#64 16 8 0x18,
          split_uninit_off (e.rb.sp - 0x1380#64) 0xb50#64 0xb58#64 8 80 0x58,
          split_uninit_off (e.rb.sp - 0x1380#64) 0xb58#64 0xb68#64 16 64 80,
          split_uninit_off (e.rb.sp - 0x1380#64) 0xb68#64 0xb70#64 8 56 64]
      unfold ptsToU64 vecNoneNicheWord
      rw [← ha798, ← hab58]; simp only [sepConj_assoc]
      sym_steps to 0x95c
      try unfold ptsToU64
      rw [ha798, hab58]
      try simp only [sepConj_assoc]
      have hb58_err :
          (ptsTo ((e.rb.sp - 0x1380#64) + 0xb58#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
           ptsTo ((e.rb.sp - 0x1380#64) + 0xb68#64) .full (leBytes64 (word64OfBytesLE (errBs.drop 16) 0)) ∗ Herr) ⊢
          SpqrErrorOwn ((e.rb.sp - 0x1380#64) + 0xb58#64) .full err := by
        have ha : (e.rb.sp - 0x1380#64) + 0xb68#64 = ((e.rb.sp - 0x1380#64) + 0xb58#64) + 16#64 := by
          rw [BitVec.add_assoc]; rfl
        rw [ha, ← hd16_eq, ← sepConj_assoc,
            ← ptsTo_split_16 ((e.rb.sp - 0x1380#64) + 0xb58#64) .full errBs (by omega) (by omega)]
        exact herr_rec _ hb58_bnd24
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hb58_err ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x370#64) 16 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x380#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x790#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x798#64) 16 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7a8#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7b0#64) 56 (by sep_frame; exact Entails.rfl) ?_ (hlen := htail56)
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x370#64 0x380#64 16 8 0x18 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x798#64 0x7a8#64 16 8 24 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x798#64 8 24 0x20 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7b0#64 0x20 56 0x58 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7e8#64 0x58 0x108 0x160 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb70#64 0xba8#64 56 0x748 0x780 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb70#64 0x12f0#64 0x780 0x30 0x7b0 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x8f0#64 0xb50#64 0x260 8 0x268 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x8f0#64 0x160 0x268 0x3c8 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x388#64 0x790#64 0x408 0x3c8 0x7d0 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x370#64 0x388#64 0x18 0x7d0 0x7e8 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x318#64 0x370#64 0x58 0x7e8 0x840 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x2c0#64 0x318#64 0x58 0x840 0x898 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x160#64 0x2c0#64 0x160 0x898 0x9f8 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
        (Entails.of_eq (pack_recvFrameSavedOwn d e.rb)) ?_
      sym_bind_regs rbCur
      have hs_cur : SimdD8To15Eq e.rb rbCur :=
        ⟨hs1.d8_eq, hs1.d9_eq, hs1.d10_eq, hs1.d11_eq, hs1.d12_eq, hs1.d13_eq, hs1.d14_eq, hs1.d15_eq⟩
      have h95c_call := recv_greater_at_95c m d e hrel h9f4 rbCur vn pb err
        (pa - d.chainFromPbPhys cpb) (sa - d.chainFromPbSlots cpb)
        rfl rfl rfl rfl hs_cur hrecv_eq (by omega) (by omega)
      have hx20_eq : rbCur.x20 = cur.x20 := rfl; rw [hx20_eq] at h95c_call
      refine Reaches.mono_pre ?_ h95c_call
      dsimp only [RecvEnv.spF]; sep_cancel
    | ok ch0 =>
      rw [hfpb] at hrecv_eq hphys_eq hslots_eq
      dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind, ChainResultOwn] at hrecv_eq ⊢
      change _ = d.decodePhys e.stateBs + (d.chainFromPbPhys cpb + (_ + _)) at hphys_eq
      change _ = d.decodeSlots e.stateBs + (d.chainFromPbSlots cpb + (_ + _)) at hslots_eq
      sym_bind_regs rFpb
      refine reaches_front1 (ChainOwn m.Block ((e.rb.sp - 0x1380#64) + 0x790#64) .full ch0)
        (by sep_frame; exact Entails.rfl)
        (chainOwn_word0_front m.Block h790_bnd58 fun w0 bs80 Hch0 hw0_ne hbs80 hrec_ch0 => ?_)
      refine reaches_front3 ctx (regsOwn rFpb) (StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380))
        (by sep_frame; exact Entails.rfl) ?_
      have ha798 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x798#64 := by
        rw [BitVec.add_assoc]; rfl
      have hab58 : ((e.rb.sp - 0x1380#64) + 0xb50#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0xb58#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [ha798,
          ptsTo_80_chain_split (e.rb.sp - 0x1380#64) 0x798#64 0x7a8#64 0x7b0#64 0x7c0#64 0x7d0#64 0x7e0#64 hbs80,
          split_uninit_off (e.rb.sp - 0x1380#64) 0x370#64 0x380#64 16 8 0x18,
          split_uninit_off (e.rb.sp - 0x1380#64) 0xb50#64 0xb58#64 8 80 0x58,
          split_uninit_off (e.rb.sp - 0x1380#64) 0xb58#64 0xb68#64 16 64 80,
          split_uninit_off (e.rb.sp - 0x1380#64) 0xb68#64 0xb70#64 8 56 64,
          split_uninit_off (e.rb.sp - 0x1380#64) 0xb70#64 0xb80#64 16 40 56,
          split_uninit_off (e.rb.sp - 0x1380#64) 0xb80#64 0xb90#64 16 24 40,
          split_uninit_off (e.rb.sp - 0x1380#64) 0xb90#64 0xba0#64 16 8 24]
      unfold ptsToU64
      have hw0_add : w0 + 1#64 ≠ 0#64 := by unfold vecNoneNicheWord at hw0_ne; intro hz; apply hw0_ne; bv_omega
      have hw0_beq : (w0 + 1#64 == 0#64) = false := beq_false_of_ne hw0_add
      rw [← ha798, ← hab58]; try simp only [sepConj_assoc]
      sym_steps to 0x25c
      try unfold ptsToU64
      rw [ha798, hab58]
      have hbs_src :=
        (ptsTo_80_chain_split (e.rb.sp - 0x1380#64) 0x798#64 0x7a8#64 0x7b0#64 0x7c0#64 0x7d0#64 0x7e0#64 hbs80).symm
      have hbs_dst :=
        (ptsTo_80_chain_split (e.rb.sp - 0x1380#64) 0xb58#64 0xb68#64 0xb70#64 0xb80#64 0xb90#64 0xba0#64 hbs80).symm
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hbs_src) ?_
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hbs_dst) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x790#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x798#64) 80 (by sep_frame; exact Entails.rfl) ?_ (hlen := hbs80)
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x370#64) 16 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x380#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x370#64 0x380#64 16 8 0x18 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x798#64 8 80 0x58 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7e8#64 0x58 0x108 0x160 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
        (Entails.of_eq (pack_recvFrameSavedOwn d e.rb)) ?_
      sym_bind_regs rbCur
      have hs_cur : SimdD8To15Eq e.rb rbCur :=
        ⟨hs1.d8_eq, hs1.d9_eq, hs1.d10_eq, hs1.d11_eq, hs1.d12_eq, hs1.d13_eq, hs1.d14_eq, hs1.d15_eq⟩
      have hp25c : (d.chainRecvKeyPhys ch0 0#64 mp.index +
          match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
          | .error _ => 0
          | .ok (ch1, _) => d.chainIntoPbPhys ch1 +
              d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) ≤
            pa - d.chainFromPbPhys cpb ∧
        e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
          (pa - d.chainFromPbPhys cpb) - (d.chainRecvKeyPhys ch0 0#64 mp.index +
            match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
            | .error _ => 0
            | .ok (ch1, _) => d.chainIntoPbPhys ch1 +
                d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) := by
        cases hrk : ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
        | error _ =>
          rw [hrk] at hphys_eq
          change _ = d.decodePhys e.stateBs + (d.chainFromPbPhys cpb + (_ + 0)) at hphys_eq
          change _ + 0 ≤ _ ∧ _ ≤ _ - (_ + 0); omega
        | ok p =>
          rcases p with ⟨ch1, _⟩; rw [hrk] at hphys_eq
          let tail := d.chainIntoPbPhys ch1 +
            d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }
          change _ = d.decodePhys e.stateBs + (d.chainFromPbPhys cpb + (_ + tail)) at hphys_eq
          change _ + tail ≤ _ ∧ _ ≤ _ - (_ + tail); omega
      have hs25c : (d.chainRecvKeySlots ch0 0#64 mp.index +
          match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
          | .error _ => 0
          | .ok (ch1, _) => d.chainIntoPbSlots ch1 +
              d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) ≤
            sa - d.chainFromPbSlots cpb ∧
        e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
          (sa - d.chainFromPbSlots cpb) - (d.chainRecvKeySlots ch0 0#64 mp.index +
            match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
            | .error _ => 0
            | .ok (ch1, _) => d.chainIntoPbSlots ch1 +
                d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) := by
        cases hrk : ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
        | error _ =>
          rw [hrk] at hslots_eq
          change _ = d.decodeSlots e.stateBs + (d.chainFromPbSlots cpb + (_ + 0)) at hslots_eq
          change _ + 0 ≤ _ ∧ _ ≤ _ - (_ + 0); omega
        | ok p =>
          rcases p with ⟨ch1, _⟩; rw [hrk] at hslots_eq
          let tail := d.chainIntoPbSlots ch1 +
            d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }
          change _ = d.decodeSlots e.stateBs + (d.chainFromPbSlots cpb + (_ + tail)) at hslots_eq
          change _ + tail ≤ _ ∧ _ ≤ _ - (_ + tail); omega
      have h25c_call := recv_greater_at_25c m d e hrel h418 h9f4 rbCur mp vn pb ch0 w0 bs80 Hch0
        (pa - d.chainFromPbPhys cpb) (sa - d.chainFromPbSlots cpb)
        rfl rfl rfl rfl hx21 rfl rfl rfl hs_cur hbs80 hrec_ch0 hrecv_eq
        (by omega) hp25c.1 hs25c.1 hp25c.2 hs25c.2
      have hx20_eq : rbCur.x20 = cur.x20 := rfl; rw [hx20_eq] at h25c_call
      refine Reaches.mono_pre ?_ h25c_call
      dsimp only [RecvEnv.spF]; sep_cancel

end LibsignalBinary.Proofs.Spqr.TopApiNegotiateGreater
