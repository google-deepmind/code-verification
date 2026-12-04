/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase

/-!
# SPQR v1.6.0 `spqr::recv` `Ordering::Greater` Tail & Equations (`TopApiNegotiateGreaterTail`)

Pure equations and post-`chainFrom` / post-`recv_key` machine-code continuations (`+0x890 .. +0x954`
and `+0x95c .. +0x97c`) for the `Ordering::Greater` (`msg.version > current_version`) branch of
**Export 32** (`spqr::recv`) in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiNegotiateGreaterTail

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append ptsTo_uninit_of_full
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left bupd_frame_l bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Version Direction Epoch EpochSecret ChainParamsPB ChainPB Chain
  VersionNegotiationPB PqRatchetState V1State States Message Error
  MsgPreamble PqRatchetStatePB SpqrApiResult
  spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith
  msgPreamble stateVersion decodeState chainFrom recv
  pbToPqRatchetState
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrOptByteVecOwn ChainPBOwn OptChainPBOwn
  OptVersionNegotiationPBOwn ChainOwn SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptPqRatchetInnerPBOwn PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (pqRatchetEncodeToVecSpec_frameX16 pqRatchetEncodeToVecSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.RelocOwn (Relocatable add_ofNat_bound ptsTo_split_16 bytes_eq_leBytes64 reaches_reloc_4th)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec_frameX16 dropGlueSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom RecvResultOwn)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SimdD8To15Eq ptsToU64_pair_eq ptsTo_48_split_add)
open LibsignalBinary.Proofs.Spqr.InitApiInner (split_uninit_zero split_uninit_off simd_stepN)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (RecvFrameSavedOwn chainIntoPbCallSpec_frameX16 chainIntoPbCallSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvStackNeed recvBranchCost recvPhysNeed recvSlotsNeed
  opt_req_le_max_of_phys_avail recv_encode_len_lt
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (RecvEnv RecvRelocFacts OptVnWordOwn optVnWord_to_pb PreInnerSomeOwn RecvAt418 RecvAt9f4)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase (
  spF_fp_sub30 spF_fp_sub20 recvScratch160_eq bring_to_front reaches_forget_front
  reaches_materialize_front reaches_reloc_front reaches_spF_props spF_off_ok spF_self_ok
  reaches_clamp_budget2_4th reaches_clamp_drop_4th spqrByteVec_words_front
  ptsTo_48_split_zero ptsTo_224_split_add pack_recvResult_err_own
)

attribute [local simp]
  chainIntoPbCallSpec_frameX16 chainIntoPbCallSpec_frameX30
  pqRatchetEncodeToVecSpec_frameX16 pqRatchetEncodeToVecSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

/-! ## 1. Pure `Ordering::Greater` Equations -/

theorem recv_eq_greater (F : ShaCompress) (K : MlKem)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {vn : VersionNegotiationPB} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp)
    (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn)
    (hinner : pre.inner = some pb)
    (hmin : ¬ (mp.version < vn.minVersion.truncate 8))
    (hgt : mp.version > 1#8) :
    recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs =
      (do
        let chain0 ← SpqrApiResult.ofError (chainFrom (spqrHkdfWith F) pre.chain (some vn))
        let (chain1, rawKey) ←
          SpqrApiResult.ofChainResult (chain0.recvKey (spqrHkdfWith F) 0#64 mp.index)
        let stOut : PqRatchetState :=
          { chain := some chain1.intoPb
            versionNegotiation := some vn
            inner := some (.v1 pb) }
        .ok { key := some rawKey, state := encodeState stOut }) := by
  unfold recv
  rw [hmp, hdec]
  dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind, stateVersion]
  rw [hinner, hvn]
  dsimp only [Version.toU8]
  have h1 : (mp.version < vn.minVersion.truncate 8) ↔ False := iff_false_intro hmin
  have hgt' : (1#8 < mp.version) := hgt
  simp only [h1, ↓reduceIte, Bool.not_true, Bool.and_false, hgt']
  cases chainFrom (spqrHkdfWith F) pre.chain (some vn) with
  | error _ => rfl
  | ok ch0 =>
    dsimp only
    cases ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
    | error _ => rfl
    | ok p => rcases p with ⟨ch1, rawKey⟩; rfl

theorem recvBranchCost_eq_greater (F : ShaCompress) (K : MlKem)
    (decodeCost : List (BitVec 8) → Nat) (encCost : PqRatchetState → Nat)
    (initInnerCost : Version → Direction → List (BitVec 8) → Nat)
    (msgDeserCost : Epoch → List (BitVec 8) → Nat) (statesFromPbCost : V1State → Nat)
    (statesRecvCost : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat)
    (statesIntoPbCost : States spqrPolyApi (spqrAuthApi F) → Nat)
    (chainFromPbCost : ChainPB → Nat)
    (chainNewCost : List (BitVec 8) → Direction → ChainParamsPB → Nat)
    (chainFromCost : Option ChainPB → Option VersionNegotiationPB → Nat)
    (chainIntoPbCost : Chain → Nat) (chainAddEpochCost : Chain → EpochSecret → Nat)
    (chainRecvKeyCost : Chain → Epoch → BitVec 32 → Nat)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {vn : VersionNegotiationPB} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn) (hinner : pre.inner = some pb)
    (hmin : ¬ (mp.version < vn.minVersion.truncate 8)) (hgt : mp.version > 1#8) :
    recvBranchCost F K decodeCost encCost initInnerCost msgDeserCost statesFromPbCost
      statesRecvCost statesIntoPbCost chainFromPbCost chainNewCost chainFromCost
      chainIntoPbCost chainAddEpochCost chainRecvKeyCost stateBs msgBs =
    decodeCost stateBs +
      ((match pre.chain with
        | some cpb => chainFromPbCost cpb
        | none =>
          match Direction.fromI32? vn.direction, vn.chainParams with
          | some dir, some cp => chainNewCost vn.authKey dir cp
          | _, _ => 0) +
       match chainFrom (spqrHkdfWith F) pre.chain (some vn) with
       | .error _ => 0
       | .ok ch0 =>
         chainRecvKeyCost ch0 0#64 mp.index +
         match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
         | .error _ => 0
         | .ok (ch1, _) =>
           chainIntoPbCost ch1 +
           encCost { chain := some ch1.intoPb, versionNegotiation := some vn,
                     inner := some (.v1 pb) }) := by
  unfold recvBranchCost
  rw [hmp, hdec]
  dsimp only [stateVersion]
  rw [hinner, hvn]
  dsimp only [Version.toU8, pbToPqRatchetState, Option.map]
  have h1 : (mp.version < vn.minVersion.truncate 8) ↔ False := iff_false_intro hmin
  have hgt' : (1#8 < mp.version) := hgt
  simp only [h1, ↓reduceIte, Bool.not_true, Bool.and_false, hgt']
  rfl

/-! ## 2. Shared `+0x95c` `chainFrom` Error Epilogue -/

set_option maxHeartbeats 400000 in
theorem recv_greater_at_95c {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d)
    (hrel : RecvRelocFacts F m.Block)
    (h9f4 : ∀ cur preVn preInner pa sa, RecvAt9f4 e cur preVn preInner pa sa)
    (cur : MachineRegs) (vn : VersionNegotiationPB) (pb : V1State)
    (err : Error) (pa sa : Nat)
    (hsp : cur.sp = e.spF) (hx29 : cur.x29 = e.fp)
    (hx19 : cur.x19 = e.sretPtr) (hx22 : cur.x22 = e.spF + 0xb50#64)
    (hsimd : SimdD8To15Eq e.rb cur)
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err err))
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x95c#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        SpqrErrorOwn (e.spF + 0xb58#64) .full err ∗
        ptsToUninit (e.spF + 0x160#64) 0x9f8 ∗
        ptsToUninit (e.spF + 0xb70#64) 0x7b0 ∗
        OptVnWordOwn m.Block e.spF cur.x20 (some vn) ∗
        ptsToUninit (e.spF + 0x30#64) 0x50 ∗
        OptPqRatchetInnerPBOwn m.Block (e.spF + 0x80#64) .full (some (.v1 pb)) ∗
        ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  have hcode := e.hcode
  refine reaches_spF_props e fun h16 hal hbnd => ?_
  have hb58_bnd : (e.spF + 0xb58#64).toNat + 24 ≤ 2 ^ 64 :=
    (spF_off_ok 0xb58 24 h16 hal hbnd).2.2
  have hsret8_bnd : (e.sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 8) (n2 := 24) (by have := e.hsret_bnd; omega)
  sep_rw [bring_to_front (SpqrErrorOwn (e.spF + 0xb58#64) .full err)]
  refine reaches_reloc_front (hrel.reloc_err err) hb58_bnd fun errBs Herr herr_len herr_rec => ?_
  rw [ptsTo_split_16 (e.spF + 0xb58#64) .full errBs (by omega) (by omega)]
  have ha68 : (e.spF + 0xb58#64) + 16#64 = e.spF + 0xb68#64 := by rw [BitVec.add_assoc]; rfl
  have hd16_len : (errBs.drop 16).length = 8 := by simp [herr_len]
  have hd16_eq := bytes_eq_leBytes64 hd16_len
  rw [ha68, hd16_eq,
      split_uninit_off e.spF 0xb70#64 0x12f0#64 0x780 0x30 0x7b0, split_uninit_off e.spF 0x12f0#64 0x1300#64 16 32 0x30,
      split_uninit_off e.spF 0x1300#64 0x1308#64 8 24 32, split_uninit_zero e.sretPtr 8#64 8 40 0x30,
      split_uninit_off e.sretPtr 8#64 0x18#64 16 24 40, split_uninit_off e.sretPtr 0x18#64 0x20#64 8 16 24]
  sep_rw [bring_to_front (ptsToUninit (e.sretPtr + 0x20#64) 16)]
  refine reaches_materialize_front (e.sretPtr + 0x20#64) 16 fun resTail hresTail => ?_
  have hcur_rw : cur = { cur with sp := e.spF, x29 := e.fp, x19 := e.sretPtr, x22 := e.spF + 0xb50#64 } := by
    cases cur; dsimp only at hsp hx29 hx19 hx22; subst hsp hx29 hx19 hx22; rfl
  conv in regsOwn _ => rw [hcur_rw]
  have ha_x22_8 : (e.spF + 0xb50#64) + 8#64 = e.spF + 0xb58#64 := by rw [BitVec.add_assoc]; rfl
  have hfp30 := spF_fp_sub30 e; have hfp20 := spF_fp_sub20 e
  rw [← hfp30, ← hfp20, ← ha_x22_8]; sym_steps to 0x9f4; rw [hfp30, hfp20, ha_x22_8]
  have hsret_err_join :
      (ptsTo (e.sretPtr + 8#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
        ptsTo (e.sretPtr + 0x18#64) .full (leBytes64 (word64OfBytesLE (errBs.drop 16) 0)) ∗ Herr) ⊢
      SpqrErrorOwn (e.sretPtr + 8#64) .full err := by
    have ha18 : e.sretPtr + 0x18#64 = (e.sretPtr + 8#64) + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha18, ← hd16_eq, ← sepConj_assoc, ← ptsTo_split_16 (e.sretPtr + 8#64) .full errBs (by omega) (by omega)]
    exact herr_rec (e.sretPtr + 8#64) hsret8_bnd
  sep_rw [hsret_err_join]
  have hpack_res := pack_recvResult_err_own m.Block e.sretPtr err resTail e.hsret_bnd hresTail
  rw [← hrecv_eq] at hpack_res; unfold vecNoneNicheWord at hpack_res
  change (ptsTo e.sretPtr .full (leBytes64 (-1#64)) ∗ SpqrErrorOwn (e.sretPtr + 8#64) .full err ∗
      ptsTo (e.sretPtr + 0x20#64) .full resTail) ⊢
    RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) at hpack_res
  sep_rw [hpack_res]
  sep_rw [bring_to_front (ptsTo (e.spF + 0xb58#64) .full (leBytes128 (word128OfBytesLE errBs 0)))]; refine reaches_forget_front ?_
  sep_rw [bring_to_front (ptsTo (e.spF + 0xb68#64) .full (leBytes64 (word64OfBytesLE (errBs.drop 16) 0)))]; refine reaches_forget_front ?_
  sep_rw [bring_to_front (ptsTo (e.spF + 0x12f0#64) .full (leBytes128 (word128OfBytesLE errBs 0)))]; refine reaches_forget_front ?_
  sep_rw [bring_to_front (ptsTo (e.spF + 0x1300#64) .full (leBytes64 (word64OfBytesLE (errBs.drop 16) 0)))]; refine reaches_forget_front ?_
  sep_rw [Entails.of_eq (split_uninit_off e.spF 0x1300#64 0x1308#64 8 24 32).symm]
  sep_rw [Entails.of_eq (split_uninit_off e.spF 0x12f0#64 0x1300#64 16 32 0x30).symm]
  sep_rw [Entails.of_eq (split_uninit_off e.spF 0xb70#64 0x12f0#64 0x780 0x30 0x7b0).symm]
  sep_rw [Entails.of_eq (split_uninit_off e.spF 0xb58#64 0xb68#64 16 8 24).symm]
  sep_rw [Entails.of_eq (split_uninit_off e.spF 0xb58#64 0xb70#64 24 0x7b0 0x7c8).symm]
  sep_rw [Entails.of_eq (split_uninit_off e.spF 0x160#64 0xb58#64 0x9f8 0x7c8 (0x1320 - 0x160)).symm]
  sym_bind_regs rbCur
  have hs_cur : SimdD8To15Eq e.rb rbCur :=
    ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq, hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
  have h9f4_call := h9f4 rbCur (some vn) (some (.v1 pb)) pa sa rfl hs_cur hpa hsa
  have hx20_eq : rbCur.x20 = cur.x20 := rfl; rw [hx20_eq] at h9f4_call
  exact Reaches.mono_pre (by dsimp only [OptPqRatchetInnerPBOwn, PreInnerSomeOwn]; sep_perm) h9f4_call

/-! ## 3. Post-`recv_key` Success Continuation (`+0x890 .. +0x954`) -/

theorem leBytes128_append64 (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  have hlo : BitVec.extractLsb' 0 64 (hi ++ lo) = lo := by
    ext i hi'
    simp only [BitVec.getElem_extractLsb', Nat.zero_add,
      BitVec.getLsbD_eq_getElem (show (i : Nat) < 64 + 64 by omega),
      BitVec.getElem_append, hi', ↓reduceDIte]
  have hhi : BitVec.extractLsb' 64 64 (hi ++ lo) = hi := by
    ext i hi'
    have hlt : 64 + (i : Nat) < 64 + 64 := by omega
    have hnlt : ¬(64 + (i : Nat) < 64) := by omega
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_eq_getElem hlt,
      BitVec.getElem_append, hnlt, ↓reduceDIte, Nat.add_sub_cancel_left]
  unfold leBytes128; rw [hlo, hhi]

theorem leBytes64_word64_leBytes64 (w : BitVec 64) :
    leBytes64 (word64OfBytesLE (leBytes64 w) 0) = leBytes64 w :=
  (bytes_eq_leBytes64 (bs := leBytes64 w) rfl).symm

theorem ptsTo_pair128 (b o o16 : BitVec 64) (w1 w2 : BitVec 128)
    (ho : o + 0x10#64 = o16 := by decide) :
    (ptsTo (b + o) .full (leBytes128 w1) ∗ ptsTo (b + o16) .full (leBytes128 w2)) =
      ptsTo (b + o) .full (leBytes128 w1 ++ leBytes128 w2) := by
  subst ho
  have h1 : (leBytes128 w1).length = 16 := rfl
  have h2 : (leBytes128 w2).length = 16 := rfl
  rw [ptsTo_append (addr := b + o) (by rw [h1, h2]; decide), h1, BitVec.add_assoc]

private theorem ptsTo_pair128_r (b o o16 : BitVec 64) (w1 w2 : BitVec 128) (R : SepProp)
    (ho : o + 0x10#64 = o16 := by decide) :
    (ptsTo (b + o) .full (leBytes128 w1) ∗ ptsTo (b + o16) .full (leBytes128 w2) ∗ R) =
      (ptsTo (b + o) .full (leBytes128 w1 ++ leBytes128 w2) ∗ R) := by
  rw [← sepConj_assoc, ptsTo_pair128 b o o16 w1 w2 ho]

private theorem ptsTo_48_ldp_split (b : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 48) :
    ptsTo b .full bs =
      (ptsTo b .full (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (b + 0x20#64) .full (leBytes128 (word128OfBytesLE bs 32))) := by
  have h1 : (leBytes128 (word128OfBytesLE bs 0)).length = 16 := rfl
  have h2 : (leBytes128 (word128OfBytesLE bs 16)).length = 16 := rfl
  rw [ptsTo_48_split_zero b h, ← sepConj_assoc,
      ptsTo_append (addr := b) (by rw [h1, h2]; decide), h1]

private theorem ptsTo_224_ldp_split (b : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 224) :
    ptsTo (b + 0x80#64) .full bs =
      (ptsTo (b + 0x80#64) .full (leBytes128 (word128OfBytesLE (bs.take 128) 0) ++ leBytes128 (word128OfBytesLE (bs.take 128) 16)) ∗
       ptsTo (b + 0xa0#64) .full (leBytes128 (word128OfBytesLE (bs.take 128) 32)) ∗
       ptsTo (b + 0xb0#64) .full (leBytes128 (word128OfBytesLE (bs.take 128) 48) ++ leBytes128 (word128OfBytesLE (bs.take 128) 64)) ∗
       ptsTo (b + 0xd0#64) .full (leBytes128 (word128OfBytesLE (bs.take 128) 80) ++ leBytes128 (word128OfBytesLE (bs.take 128) 96)) ∗
       ptsTo (b + 0xf0#64) .full (leBytes128 (word128OfBytesLE (bs.take 128) 112) ++ leBytes128 (word128OfBytesLE ((bs.drop 128).take 80) 0)) ∗
       ptsTo (b + 0x110#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 80) 16) ++ leBytes128 (word128OfBytesLE ((bs.drop 128).take 80) 32)) ∗
       ptsTo (b + 0x130#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 80) 48) ++ leBytes128 (word128OfBytesLE ((bs.drop 128).take 80) 64)) ∗
       ptsTo (b + 0x150#64) .full (leBytes128 (word128OfBytesLE (bs.drop 208) 0))) := by
  rw [ptsTo_224_split_add b 0x80#64 h]
  simp only [show (0x80#64 : BitVec 64) + 0x10#64 = 0x90#64 from rfl,
    show (0x80#64 : BitVec 64) + 0x20#64 = 0xa0#64 from rfl, show (0x80#64 : BitVec 64) + 0x30#64 = 0xb0#64 from rfl,
    show (0x80#64 : BitVec 64) + 0x40#64 = 0xc0#64 from rfl, show (0x80#64 : BitVec 64) + 0x50#64 = 0xd0#64 from rfl,
    show (0x80#64 : BitVec 64) + 0x60#64 = 0xe0#64 from rfl, show (0x80#64 : BitVec 64) + 0x70#64 = 0xf0#64 from rfl,
    show (0x80#64 : BitVec 64) + 0x80#64 = 0x100#64 from rfl, show (0x80#64 : BitVec 64) + 0x90#64 = 0x110#64 from rfl,
    show (0x80#64 : BitVec 64) + 0xa0#64 = 0x120#64 from rfl, show (0x80#64 : BitVec 64) + 0xb0#64 = 0x130#64 from rfl,
    show (0x80#64 : BitVec 64) + 0xc0#64 = 0x140#64 from rfl, show (0x80#64 : BitVec 64) + 0xd0#64 = 0x150#64 from rfl,
    ptsTo_pair128_r b 0x80#64 0x90#64, ptsTo_pair128_r b 0xb0#64 0xc0#64,
    ptsTo_pair128_r b 0xd0#64 0xe0#64, ptsTo_pair128_r b 0xf0#64 0x100#64,
    ptsTo_pair128_r b 0x110#64 0x120#64, ptsTo_pair128_r b 0x130#64 0x140#64]

def RecvFrameRegsSaved (rb : MachineRegs) : SepProp :=
  ptsTo (rb.sp - 0x60#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 0x50#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
  ptsTo (rb.sp - 0x40#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (rb.sp - 0x30#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (rb.sp - 0x20#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 0x10#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

theorem recvFrameSavedOwn_eq (rb : MachineRegs) (stackNeed : Nat) :
    RecvFrameSavedOwn rb stackNeed =
      (StackBelow (rb.sp - 0x1380#64) (stackNeed - 0x1380) ∗ RecvFrameRegsSaved rb) := by
  unfold RecvFrameSavedOwn RecvFrameRegsSaved; sep_perm

private theorem sn_step {a b c : Nat} (h : a ≤ c) : a ≤ Nat.max b c :=
  Nat.le_trans h (Nat.le_max_right b c)

theorem sn_bounds_neg {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m) :
    16 ≤ recvStackNeed d - 0x1380 ∧ d.deallocSN ≤ recvStackNeed d - 0x1380 ∧
    80 + d.deallocSN ≤ recvStackNeed d - 0x1380 ∧ d.decodeSN ≤ recvStackNeed d - 0x1380 ∧
    d.encSN ≤ recvStackNeed d - 0x1380 ∧ d.initInnerSN ≤ recvStackNeed d - 0x1380 ∧
    d.chainFromPbSN ≤ recvStackNeed d - 0x1380 ∧ d.chainNewSN ≤ recvStackNeed d - 0x1380 ∧
    d.chainFromSN ≤ recvStackNeed d - 0x1380 ∧ d.chainIntoPbSN ≤ recvStackNeed d - 0x1380 ∧
    d.chainRecvKeySN ≤ recvStackNeed d - 0x1380 ∧ d.dropChainSN ≤ recvStackNeed d - 0x1380 ∧
    d.dropPbInnerSN ≤ recvStackNeed d - 0x1380 ∧ d.dropPqSN ≤ recvStackNeed d - 0x1380 := by
  unfold recvStackNeed; rw [Nat.add_sub_cancel_left]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    repeat first | exact Nat.le_max_left _ _ | exact Nat.le_max_right _ _ | apply sn_step

theorem pack_recvFrameSavedOwn {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m) (rb : MachineRegs) :
    (StackBelow (rb.sp - 0x1380#64) (recvStackNeed d - 0x1380) ∗ RecvFrameRegsSaved rb) =
      RecvFrameSavedOwn rb (recvStackNeed d) :=
  (recvFrameSavedOwn_eq rb (recvStackNeed d)).symm

private theorem pack_pqStatePBOwn (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64)
    (vn : VersionNegotiationPB) (cpb1 : ChainPB) (pb : V1State)
    (hbnd : (spF + 0x790#64).toNat + 0x160 ≤ 2 ^ 64) :
    (OptVersionNegotiationPBOwn block (spF + 0x790#64) .full (some vn) ∗
     ChainPBOwn block (spF + 0x7c0#64) .full cpb1 ∗
     OptPqRatchetInnerPBOwn block (spF + 0x810#64) .full (some (.v1 pb))) ⊢
    PqRatchetStatePBOwn block (spF + 0x790#64) .full
      { chain := some cpb1, versionNegotiation := some vn, inner := some (.v1 pb) } := by
  unfold PqRatchetStatePBOwn OptChainPBOwn; dsimp only
  have ha30 : (spF + 0x790#64) + 0x30#64 = spF + 0x7c0#64 := by rw [BitVec.add_assoc]; rfl
  have ha80 : (spF + 0x790#64) + 0x80#64 = spF + 0x810#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha30, ha80]; exact pure_sepConj_intro_left hbnd Entails.rfl

private theorem pack_recvResult_ok_some (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (stBytes rawKey : List (BitVec 8)) (s0 s1 s2 k0 k1 k2 : BitVec 64) (Hs Hk : SepProp)
    (res : SpqrApiResult CryptoVerification.LibsignalSpqrV1.Recv)
    (hbnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hres : res = .ok { state := stBytes, key := some rawKey })
    (hs_rec : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 dst .full s0 ∗ ptsToU64 (dst + 8#64) .full s1 ∗ ptsToU64 (dst + 16#64) .full s2 ∗ Hs) ⊢
        SpqrByteVecOwn block dst .full stBytes)
    (hk_rec : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 dst .full k0 ∗ ptsToU64 (dst + 8#64) .full k1 ∗ ptsToU64 (dst + 16#64) .full k2 ∗ Hk) ⊢
        SpqrByteVecOwn block dst .full rawKey) :
    (ptsTo sretPtr .full ((leBytes64 s0 ++ leBytes64 s1) ++ (leBytes64 s2 ++ leBytes64 k0)) ∗
     ptsTo (sretPtr + 0x20#64) .full (leBytes64 k1 ++ leBytes64 k2) ∗ Hs ∗ Hk) ⊢
    RecvResultOwn block sretPtr .full res := by
  subst hres
  have hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64 := by omega
  have hsret18_24 : (sretPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 24) (n2 := 24) hbnd
  have h16_a : (leBytes64 s0 ++ leBytes64 s1).length = 16 := rfl
  have h16_b : (leBytes64 s2 ++ leBytes64 k0).length = 16 := rfl
  rw [ptsTo_append (addr := sretPtr) (by rw [h16_a, h16_b]; decide), h16_a,
      ← ptsToU64_pair_eq sretPtr s0 s1, ← ptsToU64_pair_eq (sretPtr + 16#64) s2 k0,
      ← ptsToU64_pair_eq (sretPtr + 0x20#64) k1 k2]
  have ha18 : (sretPtr + 16#64) + 8#64 = sretPtr + 0x18#64 := by rw [BitVec.add_assoc]; rfl
  have ha20 : sretPtr + 0x20#64 = (sretPtr + 0x18#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  have ha28 : (sretPtr + 0x20#64) + 8#64 = (sretPtr + 0x18#64) + 16#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [ha28, ha20, ha18]; unfold RecvResultOwn SpqrOptByteVecOwn; dsimp only
  refine pure_sepConj_intro_left hbnd ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 sretPtr .full s0 ∗ ptsToU64 (sretPtr + 8#64) .full s1 ∗
      ptsToU64 (sretPtr + 16#64) .full s2 ∗ Hs) ∗
    (ptsToU64 (sretPtr + 0x18#64) .full k0 ∗ ptsToU64 ((sretPtr + 0x18#64) + 8#64) .full k1 ∗
      ptsToU64 ((sretPtr + 0x18#64) + 16#64) .full k2 ∗ Hk)) ?_
  exact sepConj_mono (hs_rec sretPtr hsret24) (hk_rec (sretPtr + 0x18#64) hsret18_24)

attribute [local irreducible]
  recvPhysNeed recvSlotsNeed recvStackNeed RecvFrameSavedOwn RecvResultOwn recv encodeState
  OptVnWordOwn ChainOwn OptVersionNegotiationPBOwn ChainPBOwn OptChainPBOwn
  OptPqRatchetInnerPBOwn PqRatchetStatePBOwn Chain.intoPb

theorem reaches_reloc_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {sz : Nat} {P : BitVec 64 → SepProp} {ptr : BitVec 64}
    {A B Tail R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : Tail ⊢ P ptr ∗ R)
    (hrel : Relocatable sz P) (hbnd : ptr.toNat + sz ≤ 2 ^ 64)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp),
      bs.length = sz →
      (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst) →
      Reaches onExit pc (A ∗ B ∗ ptsTo ptr .full bs ∗ H ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ Tail) post := by
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hperm)) (by sep_perm))
    (reaches_reloc_4th (A := A) (B := B) (C := Carbon.emp) (rest := R) hrel hbnd
      fun bs H hlen hrec => ?_)
  exact Reaches.mono_pre (by sep_perm) (hk bs H hlen hrec)

theorem reaches_entails_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B Tail P Q R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : Tail ⊢ P ∗ R) (hpq : P ⊢ Q)
    (hk : Reaches onExit pc (A ∗ B ∗ Q ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ Tail) post :=
  Reaches.mono_pre
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (Entails.trans hperm (sepConj_mono hpq Entails.rfl)))) hk

theorem reaches_bupd_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B Tail P Q R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : Tail ⊢ P ∗ R) (hb : P ⊢ |==> Q)
    (hk : Reaches onExit pc (A ∗ B ∗ Q ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ Tail) post := by
  refine Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hperm)) ?_
  refine Reaches.bupd_left ?_ hk
  exact Entails.trans
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (Entails.trans (sepConj_mono hb Entails.rfl) (bupd_frame_r _ _))))
    (Entails.trans (sepConj_mono Entails.rfl (bupd_frame_l _ _)) (bupd_frame_l _ _))

theorem reaches_forget_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B Tail R : SepProp} (ptr : BitVec 64) {bs : List (BitVec 8)} (n : Nat)
    {post : BitVec 64 → SepProp}
    (hperm : Tail ⊢ ptsTo ptr .full bs ∗ R)
    (hk : Reaches onExit pc (A ∗ B ∗ ptsToUninit ptr n ∗ R) post)
    (hlen : bs.length = n := by simp [*, leBytes32, leBytes64, leBytes128]) :
    Reaches onExit pc (A ∗ B ∗ Tail) post :=
  reaches_bupd_4th hperm (hlen ▸ ptsTo_uninit_of_full ptr bs) hk

theorem reaches_merge_uninit_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B Tail R : SepProp} (b o o2 : BitVec 64) (n1 n2 m : Nat) {post : BitVec 64 → SepProp}
    (hperm : Tail ⊢ (ptsToUninit (b + o) n1 ∗ ptsToUninit (b + o2) n2) ∗ R)
    (hk : Reaches onExit pc (A ∗ B ∗ ptsToUninit (b + o) m ∗ R) post)
    (hn : n1 + n2 = m := by rfl) (ho : o + BitVec.ofNat 64 n1 = o2 := by decide)
    (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) : Reaches onExit pc (A ∗ B ∗ Tail) post :=
  reaches_entails_4th hperm (Entails.of_eq (split_uninit_off b o o2 n1 n2 m hn ho h64).symm) hk

theorem reaches_merge_uninit_zero_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B Tail R : SepProp} (b o2 : BitVec 64) (n1 n2 m : Nat) {post : BitVec 64 → SepProp}
    (hperm : Tail ⊢ (ptsToUninit b n1 ∗ ptsToUninit (b + o2) n2) ∗ R)
    (hk : Reaches onExit pc (A ∗ B ∗ ptsToUninit b m ∗ R) post)
    (hn : n1 + n2 = m := by rfl) (ho : BitVec.ofNat 64 n1 = o2 := by decide)
    (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) : Reaches onExit pc (A ∗ B ∗ Tail) post :=
  reaches_entails_4th hperm (Entails.of_eq (split_uninit_zero b o2 n1 n2 m hn ho h64).symm) hk

theorem spqrByteVec_words_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (block : BitVec 64 → Nat → SepProp) {ptr : BitVec 64} {bs : List (BitVec 8)}
    {A B C rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ (w0 w1 w2 : BitVec 64) (H : SepProp),
      (∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
        (ptsToU64 dst .full w0 ∗ ptsToU64 (dst + 8#64) .full w1 ∗ ptsToU64 (dst + 16#64) .full w2 ∗ H) ⊢
          SpqrByteVecOwn block dst .full bs) →
      Reaches onExit pc
        (A ∗ B ∗ C ∗ ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗
          ptsToU64 (ptr + 16#64) .full w2 ∗ H ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ SpqrByteVecOwn block ptr .full bs ∗ rest) post := by
  refine Reaches.mono_pre (by sep_perm)
    (spqrByteVec_words_front block (ptr := ptr) (bs := bs)
      (rest := A ∗ B ∗ C ∗ rest) fun w0 w1 w2 H hrec => ?_)
  exact Reaches.mono_pre (by sep_perm) (hk w0 w1 w2 H hrec)

set_option maxHeartbeats 400000 in
private theorem recv_greater_at_924 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d)
    (h418 : ∀ cur pa sa, RecvAt418 e cur pa sa)
    (cur : MachineRegs) (stOut : PqRatchetState) (rawKey : List (BitVec 8))
    (k0 k1 k2 : BitVec 64) (Hk : SepProp) (pa sa : Nat)
    (hsp : cur.sp = e.spF) (hx29 : cur.x29 = e.fp)
    (hx19 : cur.x19 = e.sretPtr) (hx22 : cur.x22 = e.spF + 0xb50#64)
    (hx0 : cur.x0 = e.spF + 0xb50#64) (hx1 : cur.x1 = e.spF + 0x790#64)
    (hsimd : SimdD8To15Eq e.rb cur)
    (hk_rec : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 dst .full k0 ∗ ptsToU64 (dst + 8#64) .full k1 ∗
        ptsToU64 (dst + 16#64) .full k2 ∗ Hk) ⊢
      SpqrByteVecOwn m.Block dst .full rawKey)
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs =
      .ok { state := encodeState stOut, key := some rawKey })
    (hphys_enc : d.encPhys stOut ≤ pa) (hslots_enc : d.encSlots stOut ≤ sa)
    (hpa_rem : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa - d.encPhys stOut)
    (hsa_rem : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa - d.encSlots stOut) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x924#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        PqRatchetStatePBOwn m.Block (e.spF + 0x790#64) .full stOut ∗
        ptsTo (e.spF + 0x370#64) .full (leBytes64 k0 ++ leBytes64 k1) ∗
        ptsToU64 (e.spF + 0x380#64) .full k2 ∗ Hk ∗
        ptsToUninit e.spF 0x30 ∗ ptsToUninit (e.spF + 0x30#64) 0x50 ∗
        ptsToUninit (e.spF + 0x80#64) 0xe0 ∗ ptsToUninit (e.spF + 0x160#64) 0x160 ∗
        ptsToUninit (e.spF + 0x2c0#64) 0x58 ∗ ptsToUninit (e.spF + 0x318#64) 0x58 ∗
        ptsToUninit (e.spF + 0x388#64) 0x408 ∗ ptsToUninit (e.spF + 0x8f0#64) 0x260 ∗
        ptsToUninit (e.spF + 0xb50#64) 0x58 ∗ ptsToUninit (e.spF + 0xba8#64) 0x748 ∗
        ptsToUninit (e.spF + 0x12f0#64) 0x30 ∗ ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  have hcode := e.hcode; have hven_924 := e.hpl.ven_0x924; have hven_950 := e.hpl.ven_0x950
  have hsret_al := e.hsret_al; have hsret_bnd := e.hsret_bnd
  obtain ⟨_s0, _s1, _s2, _s3, hsn_enc, _s5, _s6, _s7, _s8, _s9, _s10, _s11, _s12, hsn_dropPq⟩ :=
    sn_bounds_neg d
  refine reaches_spF_props e fun h16 hal hbnd => ?_
  obtain ⟨hb50_nz, hb50_al, hb50_bnd24⟩ := spF_off_ok 0xb50 24 h16 hal hbnd
  obtain ⟨h790_nz, h790_al, h790_bnd⟩ := spF_off_ok 0x790 0x160 h16 hal hbnd
  rw [split_uninit_off e.spF 0xb50#64 0xb68#64 24 0x40 0x58, recvFrameSavedOwn_eq]
  have hcur_rw : cur = { cur with sp := e.spF, x29 := e.fp, x19 := e.sretPtr,
                                   x22 := e.spF + 0xb50#64, x0 := e.spF + 0xb50#64,
                                   x1 := e.spF + 0x790#64 } := by
    cases cur; dsimp only at hsp hx29 hx19 hx22 hx0 hx1
    subst hsp hx29 hx19 hx22 hx0 hx1; rfl
  conv in regsOwn _ => rw [hcur_rw]
  dsimp only [RecvEnv.spF] at hal hb50_nz hb50_al hb50_bnd24 h790_nz h790_al h790_bnd ⊢
  simp only [sepConj_assoc]
  have henc_len : (encodeState stOut).length < 2 ^ 62 :=
    recv_encode_len_lt F K e.hstate_lt32 hrecv_eq
  have henc_call := d.encode_to_vec_ok (e.spF + 0xb50#64) (e.spF + 0x790#64) .full stOut pa sa
  dsimp only [RecvEnv.spF] at henc_call
  sym_call henc_call
  have hs2 := simd_stepN (by assumption) hsimd
  refine reaches_clamp_budget2_4th m ?_
  refine spqrByteVec_words_4th m.Block fun s0 s1 s2 Hs hs_rec => ?_
  have hb60_eq : ((e.rb.sp - 0x1380#64) + 0xb50#64) + 16#64 = (e.rb.sp - 0x1380#64) + 0xb60#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [hb60_eq]
  have hs01 := ptsToU64_pair_eq ((e.rb.sp - 0x1380#64) + 0xb50#64) s0 s1
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hs01) ?_
  rw [split_uninit_off (e.rb.sp - 0x1380#64) 0xb68#64 0xb78#64 16 0x30 0x40,
      split_uninit_off (e.rb.sp - 0x1380#64) 0xb78#64 0xb80#64 8 0x28 0x30]
  have ha_x22_18 : ((e.rb.sp - 0x1380#64) + 0xb50#64) + 0x18#64 =
      (e.rb.sp - 0x1380#64) + 0xb68#64 := by rw [BitVec.add_assoc]; rfl
  rw [← ha_x22_18]; try unfold ptsToU64
  simp only [sepConj_assoc]
  sym_steps to 0x940
  rw [ha_x22_18]; try unfold ptsToU64
  simp only [leBytes128_append64]
  have hk01_split := (ptsToU64_pair_eq ((e.rb.sp - 0x1380#64) + 0xb68#64) k0 k1).symm
  have hb70_eq : ((e.rb.sp - 0x1380#64) + 0xb68#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0xb70#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [hb70_eq] at hk01_split; unfold ptsToU64 at hk01_split
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hk01_split) ?_
  have hs2k0 : (ptsTo ((e.rb.sp - 0x1380#64) + 0xb60#64) .full (leBytes64 s2) ∗
      ptsTo ((e.rb.sp - 0x1380#64) + 0xb68#64) .full (leBytes64 k0)) =
    ptsTo ((e.rb.sp - 0x1380#64) + 0xb60#64) .full (leBytes64 s2 ++ leBytes64 k0) := by
    have ha : ((e.rb.sp - 0x1380#64) + 0xb60#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0xb68#64 := by rw [BitVec.add_assoc]; rfl
    rw [← ha]; exact ptsToU64_pair_eq _ s2 k0
  have hk1k2 : (ptsTo ((e.rb.sp - 0x1380#64) + 0xb70#64) .full (leBytes64 k1) ∗
      ptsTo ((e.rb.sp - 0x1380#64) + 0xb78#64) .full (leBytes64 k2)) =
    ptsTo ((e.rb.sp - 0x1380#64) + 0xb70#64) .full (leBytes64 k1 ++ leBytes64 k2) := by
    have ha : ((e.rb.sp - 0x1380#64) + 0xb70#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0xb78#64 := by rw [BitVec.add_assoc]; rfl
    rw [← ha]; exact ptsToU64_pair_eq _ k1 k2
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hs2k0) ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hk1k2) ?_
  rw [split_uninit_zero e.sretPtr 0x20#64 32 16 0x30]; simp only [sepConj_assoc]; sym_steps
  simp only [leBytes128_append64]
  have hdrop_call := d.drop_pq_state_ok (e.spF + 0x790#64) stOut (pa - d.encPhys stOut) (sa - d.encSlots stOut)
  dsimp only [RecvEnv.spF] at hdrop_call; sym_call hdrop_call
  have hs3 := simd_stepN (by assumption) hs2
  refine reaches_clamp_drop_4th m ?_; sym_steps to 0x418
  have hpack_ok := pack_recvResult_ok_some m.Block e.sretPtr (encodeState stOut) rawKey s0 s1 s2 k0 k1 k2 Hs Hk _ e.hsret_bnd hrecv_eq hs_rec hk_rec
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hpack_ok ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x370#64) 16 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x380#64) 8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb50#64) 16 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb60#64) 16 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb70#64) 16 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x370#64 0x380#64 16 8 0x18 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb70#64 0xb80#64 16 0x28 0x38 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb60#64 0xb70#64 16 0x38 0x48 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xb60#64 16 0x48 0x58 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq (recvScratch160_eq (e.rb.sp - 0x1380#64)).symm) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x30#64 0x80#64 0x50 0xe0 0x130 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_zero_4th (e.rb.sp - 0x1380#64) 0x30#64 0x30 0x130 0x160 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_zero_4th (e.rb.sp - 0x1380#64) 0x160#64 0x160 (0x1320 - 0x160) 0x1320 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq (pack_recvFrameSavedOwn d e.rb)) ?_
  sym_bind_regs rbCur
  have hs_cur : SimdD8To15Eq e.rb rbCur :=
    ⟨hs3.d8_eq, hs3.d9_eq, hs3.d10_eq, hs3.d11_eq, hs3.d12_eq, hs3.d13_eq, hs3.d14_eq, hs3.d15_eq⟩
  have h418_call := h418 rbCur (pa - d.encPhys stOut) (sa - d.encSlots stOut)
    rfl hs_cur hpa_rem hsa_rem
  refine Reaches.mono_pre ?_ h418_call
  dsimp only [RecvEnv.spF]; sep_perm

set_option maxHeartbeats 400000 in
private theorem recv_greater_at_8ac {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d) (hrel : RecvRelocFacts F m.Block)
    (h418 : ∀ cur pa sa, RecvAt418 e cur pa sa)
    (cur : MachineRegs) (vn : VersionNegotiationPB) (pb : V1State)
    (cpb1 : ChainPB) (rawKey : List (BitVec 8))
    (k0 k1 k2 : BitVec 64) (Hk : SepProp) (pa sa : Nat)
    (hsp : cur.sp = e.spF) (hx29 : cur.x29 = e.fp) (hx19 : cur.x19 = e.sretPtr)
    (hx21 : cur.x21 = e.spF + 0x790#64) (hx22 : cur.x22 = e.spF + 0xb50#64)
    (hsimd : SimdD8To15Eq e.rb cur)
    (hk_rec : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 dst .full k0 ∗ ptsToU64 (dst + 8#64) .full k1 ∗
        ptsToU64 (dst + 16#64) .full k2 ∗ Hk) ⊢ SpqrByteVecOwn m.Block dst .full rawKey)
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs =
      .ok { state := encodeState { chain := some cpb1, versionNegotiation := some vn,
                                   inner := some (.v1 pb) }, key := some rawKey })
    (hphys_enc : d.encPhys { chain := some cpb1, versionNegotiation := some vn, inner := some (.v1 pb) } ≤ pa)
    (hslots_enc : d.encSlots { chain := some cpb1, versionNegotiation := some vn, inner := some (.v1 pb) } ≤ sa)
    (hpa_rem : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
      pa - d.encPhys { chain := some cpb1, versionNegotiation := some vn, inner := some (.v1 pb) })
    (hsa_rem : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
      sa - d.encSlots { chain := some cpb1, versionNegotiation := some vn, inner := some (.v1 pb) }) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x8ac#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        OptVersionNegotiationPBOwn m.Block e.spF .full (some vn) ∗
        ptsToUninit (e.spF + 0x30#64) 0x50 ∗
        OptPqRatchetInnerPBOwn m.Block (e.spF + 0x80#64) .full (some (.v1 pb)) ∗
        ptsToUninit (e.spF + 0x160#64) 0x160 ∗ ptsToUninit (e.spF + 0x2c0#64) 0x58 ∗
        ptsToUninit (e.spF + 0x318#64) 0x58 ∗
        ptsTo (e.spF + 0x370#64) .full (leBytes64 k0 ++ leBytes64 k1) ∗
        ptsTo (e.spF + 0x380#64) .full (leBytes64 k2) ∗ Hk ∗
        ptsToUninit (e.spF + 0x388#64) 0x408 ∗ ptsToUninit (e.spF + 0x790#64) 0x30 ∗
        ChainPBOwn m.Block (e.spF + 0x7c0#64) .full cpb1 ∗
        ptsToUninit (e.spF + 0x810#64) 0xe0 ∗ ptsToUninit (e.spF + 0x8f0#64) 0x260 ∗
        ptsToUninit (e.spF + 0xb50#64) 0x58 ∗ ptsToUninit (e.spF + 0xba8#64) 0x748 ∗
        ptsToUninit (e.spF + 0x12f0#64) 0x30 ∗ ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗ m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  let stOut : PqRatchetState := { chain := some cpb1, versionNegotiation := some vn, inner := some (.v1 pb) }
  have hcode := e.hcode
  refine reaches_spF_props e fun h16 hal hbnd => ?_
  have h790_bnd := (spF_off_ok 0x790 0x160 h16 hal hbnd).2.2
  have hsp0_bnd := (spF_self_ok 0x30 h16 hal hbnd).2.2
  have h80_bnd := (spF_off_ok 0x80 0xe0 h16 hal hbnd).2.2
  have h810_bnd := (spF_off_ok 0x810 0xe0 h16 hal hbnd).2.2
  have h790_48_bnd := (spF_off_ok 0x790 48 h16 hal hbnd).2.2
  rw [recvFrameSavedOwn_eq]
  have hcur_rw : cur = { cur with sp := e.spF, x29 := e.fp, x19 := e.sretPtr,
                                   x21 := e.spF + 0x790#64, x22 := e.spF + 0xb50#64 } := by
    cases cur; dsimp only at hsp hx29 hx19 hx21 hx22; subst hsp hx29 hx19 hx21 hx22; rfl
  conv in regsOwn _ => rw [hcur_rw]
  dsimp only [RecvEnv.spF] at hal hsp0_bnd h80_bnd h790_bnd h810_bnd h790_48_bnd ⊢
  simp only [sepConj_assoc]
  refine reaches_reloc_any (by sep_frame; exact Entails.rfl) (hrel.reloc_vn (some vn)) hsp0_bnd
    fun vnBs Hvn hvn_len hvn_rec => ?_
  refine reaches_reloc_any (by sep_frame; exact Entails.rfl) (hrel.reloc_opt_inner_pb (some (.v1 pb))) h80_bnd
    fun inBs Hin hin_len hin_rec => ?_
  rw [ptsTo_48_ldp_split (e.rb.sp - 0x1380#64) hvn_len, ptsTo_224_ldp_split (e.rb.sp - 0x1380#64) hin_len,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x790#64 0x7a0#64 16 32 0x30, split_uninit_off (e.rb.sp - 0x1380#64) 0x7a0#64 0x7b0#64 16 16 32,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x810#64 0x820#64 16 208 0xe0, split_uninit_off (e.rb.sp - 0x1380#64) 0x820#64 0x830#64 16 192 208,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x830#64 0x840#64 16 176 192, split_uninit_off (e.rb.sp - 0x1380#64) 0x840#64 0x850#64 16 160 176,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x850#64 0x860#64 16 144 160, split_uninit_off (e.rb.sp - 0x1380#64) 0x860#64 0x870#64 16 128 144,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x870#64 0x880#64 16 112 128, split_uninit_off (e.rb.sp - 0x1380#64) 0x880#64 0x890#64 16 96 112,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x890#64 0x8a0#64 16 80 96, split_uninit_off (e.rb.sp - 0x1380#64) 0x8a0#64 0x8b0#64 16 64 80,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x8b0#64 0x8c0#64 16 48 64, split_uninit_off (e.rb.sp - 0x1380#64) 0x8c0#64 0x8d0#64 16 32 48,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x8d0#64 0x8e0#64 16 16 32]
  simp only [sepConj_assoc]; sym_steps to 0x924
  have hvn_src := (ptsTo_48_ldp_split (e.rb.sp - 0x1380#64) hvn_len).symm
  have hin_src := (ptsTo_224_ldp_split (e.rb.sp - 0x1380#64) hin_len).symm
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hvn_src) ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hin_src) ?_
  refine reaches_forget_4th (e.rb.sp - 0x1380#64) 0x30 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x80#64) 0xe0 (by sep_frame; exact Entails.rfl) ?_
  have hvn_dst :
      (ptsTo ((e.rb.sp - 0x1380#64) + 0x790#64) .full (leBytes128 (word128OfBytesLE vnBs 0)) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x7a0#64) .full (leBytes128 (word128OfBytesLE vnBs 16)) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x7b0#64) .full (leBytes128 (word128OfBytesLE vnBs 32)) ∗ Hvn) ⊢
      OptVersionNegotiationPBOwn m.Block ((e.rb.sp - 0x1380#64) + 0x790#64) .full (some vn) := by
    have h48 := (ptsTo_48_split_add (e.rb.sp - 0x1380#64) 0x790#64 hvn_len).symm
    exact Entails.trans (by simp only [sepConj_assoc]; exact Entails.rfl)
      (Entails.trans (sepConj_mono_left Hvn (Entails.of_eq h48)) (hvn_rec _ h790_48_bnd))
  have hin_dst :
      (ptsTo ((e.rb.sp - 0x1380#64) + 0x810#64) .full (leBytes128 (word128OfBytesLE (inBs.take 128) 0)) ∗ ptsTo ((e.rb.sp - 0x1380#64) + 0x820#64) .full (leBytes128 (word128OfBytesLE (inBs.take 128) 16)) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x830#64) .full (leBytes128 (word128OfBytesLE (inBs.take 128) 32)) ∗ ptsTo ((e.rb.sp - 0x1380#64) + 0x840#64) .full (leBytes128 (word128OfBytesLE (inBs.take 128) 48)) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x850#64) .full (leBytes128 (word128OfBytesLE (inBs.take 128) 64)) ∗ ptsTo ((e.rb.sp - 0x1380#64) + 0x860#64) .full (leBytes128 (word128OfBytesLE (inBs.take 128) 80)) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x870#64) .full (leBytes128 (word128OfBytesLE (inBs.take 128) 96)) ∗ ptsTo ((e.rb.sp - 0x1380#64) + 0x880#64) .full (leBytes128 (word128OfBytesLE (inBs.take 128) 112)) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x890#64) .full (leBytes128 (word128OfBytesLE ((inBs.drop 128).take 80) 0)) ∗ ptsTo ((e.rb.sp - 0x1380#64) + 0x8a0#64) .full (leBytes128 (word128OfBytesLE ((inBs.drop 128).take 80) 16)) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x8b0#64) .full (leBytes128 (word128OfBytesLE ((inBs.drop 128).take 80) 32)) ∗ ptsTo ((e.rb.sp - 0x1380#64) + 0x8c0#64) .full (leBytes128 (word128OfBytesLE ((inBs.drop 128).take 80) 48)) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x8d0#64) .full (leBytes128 (word128OfBytesLE ((inBs.drop 128).take 80) 64)) ∗ ptsTo ((e.rb.sp - 0x1380#64) + 0x8e0#64) .full (leBytes128 (word128OfBytesLE (inBs.drop 208) 0)) ∗ Hin) ⊢
      OptPqRatchetInnerPBOwn m.Block ((e.rb.sp - 0x1380#64) + 0x810#64) .full (some (.v1 pb)) := by
    have h224 := (ptsTo_224_split_add (e.rb.sp - 0x1380#64) 0x810#64 hin_len).symm
    exact Entails.trans (by simp only [sepConj_assoc]; exact Entails.rfl)
      (Entails.trans (sepConj_mono_left Hin (Entails.of_eq h224)) (hin_rec _ h810_bnd))
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hvn_dst ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hin_dst ?_
  have hpack_pq := pack_pqStatePBOwn m.Block (e.rb.sp - 0x1380#64) vn cpb1 pb h790_bnd
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hpack_pq ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
    (Entails.of_eq (pack_recvFrameSavedOwn d e.rb)) ?_
  sym_bind_regs rMid
  have hs_mid : SimdD8To15Eq e.rb rMid :=
    ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
     hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
  have h924_call := recv_greater_at_924 m d e h418 rMid stOut rawKey k0 k1 k2 Hk pa sa
    rfl rfl rfl rfl rfl rfl hs_mid hk_rec hrecv_eq
    (by dsimp only [stOut]; omega) (by dsimp only [stOut]; omega)
    (by dsimp only [stOut]; omega) (by dsimp only [stOut]; omega)
  refine Reaches.mono_pre ?_ h924_call
  try unfold ptsToU64
  dsimp only [RecvEnv.spF]; sep_perm

set_option maxHeartbeats 400000 in
theorem recv_greater_at_890 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d) (hrel : RecvRelocFacts F m.Block)
    (h418 : ∀ cur pa sa, RecvAt418 e cur pa sa)
    (cur : MachineRegs) (vn : VersionNegotiationPB) (pb : V1State)
    (ch1 : Chain) (rawKey : List (BitVec 8))
    (k0 k1 k2 : BitVec 64) (Hk : SepProp) (pa sa : Nat)
    (hsp : cur.sp = e.spF) (hx29 : cur.x29 = e.fp) (hx19 : cur.x19 = e.sretPtr)
    (hx21 : cur.x21 = e.spF + 0x790#64) (hx22 : cur.x22 = e.spF + 0xb50#64)
    (hsimd : SimdD8To15Eq e.rb cur)
    (hk_rec : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 dst .full k0 ∗ ptsToU64 (dst + 8#64) .full k1 ∗
        ptsToU64 (dst + 16#64) .full k2 ∗ Hk) ⊢ SpqrByteVecOwn m.Block dst .full rawKey)
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs =
      .ok { state := encodeState { chain := some ch1.intoPb, versionNegotiation := some vn,
                                   inner := some (.v1 pb) }, key := some rawKey })
    (hpa_max : pa ≤ MAX_MALLOC_REQ)
    (hphys_need : d.chainIntoPbPhys ch1 +
      d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) } ≤ pa)
    (hslots_need : d.chainIntoPbSlots ch1 +
      d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) } ≤ sa)
    (hpa_rem : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
      pa - (d.chainIntoPbPhys ch1 +
        d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }))
    (hsa_rem : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
      sa - (d.chainIntoPbSlots ch1 +
        d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) })) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x890#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        ptsTo (e.spF + 0xb50#64) .full (leBytes64 k0 ++ leBytes64 k1) ∗
        ptsTo (e.spF + 0xb60#64) .full (leBytes64 k2) ∗ Hk ∗
        ChainOwn m.Block (e.spF + 0x2c0#64) .full ch1 ∗
        OptVnWordOwn m.Block e.spF cur.x20 (some vn) ∗
        ptsToUninit (e.spF + 0x30#64) 0x50 ∗
        OptPqRatchetInnerPBOwn m.Block (e.spF + 0x80#64) .full (some (.v1 pb)) ∗
        ptsToUninit (e.spF + 0x160#64) 0x160 ∗ ptsToUninit (e.spF + 0x318#64) 0x58 ∗
        ptsToUninit (e.spF + 0x370#64) 0x18 ∗ ptsToUninit (e.spF + 0x388#64) 0x408 ∗
        ptsToUninit (e.spF + 0x790#64) 0x160 ∗ ptsToUninit (e.spF + 0x8f0#64) 0x260 ∗
        ptsToUninit (e.spF + 0xb68#64) 0x40 ∗ ptsToUninit (e.spF + 0xba8#64) 0x748 ∗
        ptsToUninit (e.spF + 0x12f0#64) 0x30 ∗ ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗ m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  have hcode := e.hcode; have hven_8a8 := e.hpl.ven_0x8a8
  obtain ⟨_s0, _s1, _s2, _s3, _s4, _s5, _s6, _s7, _s8, hsn_into, _s10, _s11, _s12, _s13⟩ :=
    sn_bounds_neg d
  refine reaches_spF_props e fun h16 hal hbnd => ?_
  obtain ⟨h2c0_nz, h2c0_al, h2c0_bnd⟩ := spF_off_ok 0x2c0 0x58 h16 hal hbnd
  obtain ⟨h7c0_nz, h7c0_al, h7c0_bnd⟩ := spF_off_ok 0x7c0 0x50 h16 hal hbnd
  have hvn_pb := optVnWord_to_pb m.Block e.spF cur.x20 (some vn)
  rw [split_uninit_off e.spF 0x370#64 0x380#64 16 8 0x18,
      split_uninit_off e.spF 0x790#64 0x7c0#64 0x30 0x130 0x160,
      split_uninit_off e.spF 0x7c0#64 0x810#64 0x50 0xe0 0x130,
      recvFrameSavedOwn_eq]
  simp only [sepConj_assoc]
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hvn_pb ?_
  have hcur_rw : cur = { cur with sp := e.spF, x29 := e.fp, x19 := e.sretPtr,
                                   x21 := e.spF + 0x790#64, x22 := e.spF + 0xb50#64 } := by
    cases cur; dsimp only at hsp hx29 hx19 hx21 hx22; subst hsp hx29 hx19 hx21 hx22; rfl
  conv in regsOwn _ => rw [hcur_rw]
  dsimp only [RecvEnv.spF] at hal h2c0_nz h2c0_bnd h2c0_al h7c0_nz h7c0_bnd h7c0_al ⊢
  sym_steps
  try unfold ptsToU64
  simp only [leBytes128_append64]
  have hlinks_max : 112 * ch1.links.length ≤ MAX_MALLOC_REQ :=
    opt_req_le_max_of_phys_avail (Nat.le_trans (d.chainIntoPb_phys_ge ch1) (by omega)) hpa_max
  have hinto_call := d.chain_into_pb_ok (e.spF + 0x2c0#64) (e.spF + 0x7c0#64) ch1 pa sa
  dsimp only [RecvEnv.spF] at hinto_call
  have hphys_into : d.chainIntoPbPhys ch1 ≤ pa := by omega
  have hslots_into : d.chainIntoPbSlots ch1 ≤ sa := by omega
  sym_call hinto_call
  have hs1 := simd_stepN (by assumption) hsimd
  refine reaches_clamp_budget2_4th m ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb50#64) 16 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb60#64) 8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb60#64 0xb68#64 8 0x40 0x48
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xb60#64 16 0x48 0x58
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
    (Entails.of_eq (pack_recvFrameSavedOwn d e.rb)) ?_
  sym_bind_regs r8ac
  have hs_8ac : SimdD8To15Eq e.rb r8ac :=
    ⟨hs1.d8_eq, hs1.d9_eq, hs1.d10_eq, hs1.d11_eq, hs1.d12_eq, hs1.d13_eq, hs1.d14_eq, hs1.d15_eq⟩
  have h8ac_call := recv_greater_at_8ac m d e hrel h418 r8ac vn pb ch1.intoPb rawKey k0 k1 k2 Hk
    (pa - d.chainIntoPbPhys ch1) (sa - d.chainIntoPbSlots ch1)
    rfl rfl rfl rfl rfl hs_8ac hk_rec hrecv_eq (by omega) (by omega) (by omega) (by omega)
  refine Reaches.mono_pre ?_ h8ac_call
  dsimp only [RecvEnv.spF]; sep_perm

end LibsignalBinary.Proofs.Spqr.TopApiNegotiateGreaterTail
