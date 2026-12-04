/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntRespMax -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets
import Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# `CompParamsFit`, `qenc` Shape Soundness, `encode_authRdec`, & `QueryArgOK` Bridges (`PqCanonAuthIntDynArgs`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynArgs

open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (PB Ty bundleV drKeyOfV hdrV pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes PreKeyBundleInput PreKeyMsg QueryBudget Setup SetupFits32)
open _root_.SignalPqxdh.Costed (authCodec authQenc authQT authRT authRdec pqPrfHmacIface
  preKeyMsgOfV preKeyMsgV)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (prfHmac1KeyKindProgH)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_nat_len_le
  encode_uint32_pqxdh_len)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (EnvAvoidsDh avoidsDhSecrets_of_not_contains
  compNoDhB_sound containsDhSecretsB)
open Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed (hmH_noDh_handle)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfHmacC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthHmDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynCaps (hmKmax hmWorstAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (B_byte0 EvalParams Lin10
  VShp VShpOK isFixedSortB shpFitsB wfShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound (CompParamsFit QueryArgOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach (B_dom0 B_mk0 HmFullStTy
  L_list0 N_nat0 hmBaseParams hmN0 nat32Shp qFullShp qRecvArgShp qRecvHdrShp qRecvMsgShp
  qSendArgShp qSendBundleShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntRespMax (P_respMax bBits bundleBits
  drkBits hdrBits optU32BBits pkmBits pureW0Shp respMaxBits)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (AuHmShortDom AuIntSide)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonTSplit pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canonSpace_lt_two_pow_w_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth noDhSecretsAuth_of_avoidsDh)

private theorem q_total_mul_lt_two_pow_w {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hSide : AuIntSide S b w n) :
    2 ^ 20 * (b.q_total + 1) + 2 ^ 40 < 2 ^ w := by
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hSide.1.1
  by_cases hq : b.q_total ≤ 2 ^ 30
  · have hlt : 2 ^ 20 * (b.q_total + 1) + 2 ^ 40 < 2 ^ 64 := by omega
    exact lt_of_lt_of_le hlt h64
  · have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hSide.2.2.2
    have hnIO : 2 ^ 20 ≤ authNIO n := le_max_right _ _
    have hmul : 500 * ((b.q_total + 1) * (2 ^ 20 + 1)) ≤
        500 * ((b.q_total + 1) * (authNIO n + 1)) :=
      Nat.mul_le_mul_left 500 (Nat.mul_le_mul_left (b.q_total + 1) (by omega))
    have hmin : 500 * ((b.q_total + 1) * (authNIO n + 1)) ≤
        min (pqCanonTUnif S b (authNIO n)) (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) :=
      le_min (by unfold pqCanonTUnif; omega) (by unfold pqCanonTSplit; omega)
    have hcs : 500 * ((b.q_total + 1) * (2 ^ 20 + 1)) < 2 ^ w := by
      unfold canonSpace at hsp; omega
    omega

theorem hmCompParamsFit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ b.q_total)
    {B_byte B_ad B_arg : Lin10}
    (hBm : B_byte.m0 = 0 ∧ B_byte.m1 = 0)
    (hBeval : ∀ (P' : EvalParams), P'.W0 ≤ 116508 → B_byte.eval P' ≤ 2500000)
    (hAm : B_ad.m0 = 0 ∧ B_ad.m1 = 0)
    (hGm : B_arg.m0 = 0 ∧ B_arg.m1 = 0)
    (P : EvalParams)
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = hmN0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0) :
    CompParamsFit w (hmKmax b) B_byte B_mk0 B_dom0 B_ad B_arg L_list0 N_nat0 P := by
  have hw192 : w ≤ 192 := hSide.1.2
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hSide.1.1
  have hqBound := q_total_mul_lt_two_pow_w hSide
  have hW0_le : P.W0 ≤ 116508 := by omega
  have hN0_le : P.N0 ≤ b.q_total + 1 := by rw [hN0]; unfold hmN0; omega
  have hKm_le : hmKmax b ≤ 3 * b.q_total + 400 := by unfold hmKmax; omega
  have hFitsK : Fits w (hmKmax b) := by unfold Fits; omega
  have hBp : B_byte.eval P ≤ 2500000 := hBeval P hW0_le
  have hFitsB : Fits w (16 * w * (32 * (B_byte.eval P / 32 + 2) + 1) + 9 * B_byte.eval P + 1536) := by
    unfold Fits
    have hm : 16 * w * (32 * (B_byte.eval P / 32 + 2) + 1) ≤
        16 * 192 * (32 * (2500000 / 32 + 2) + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (by omega)
    exact lt_of_lt_of_le (by omega) h64
  refine ⟨⟨hSide.1.1, hw192, hW, hFitsK, hBm, hFitsB, le_max_left 400 _, by omega, by omega,
    fun r0' r1' hr0' hr1' => ⟨?_, ?_⟩⟩,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hAm, hGm, by unfold Fits; omega, fun r0' r1' => ?_⟩
  · unfold Fits; dsimp only [L_list0, Lin10.eval]; omega
  · unfold Fits; dsimp only [N_nat0, Lin10.eval]; omega
  · dsimp only [N_nat0, Lin10.eval]; omega

private theorem authQuery_wire_bytes_le {S : Setup} {q_cap : ℕ} :
    (∀ u i bu m0 m1, ((authGame S).encQ (.sendOPK u i bu m0 m1)).length ≤ q_cap →
      9 * (bu.ikB.length + bu.spkB.length + bu.spkSig.length +
        (bu.opkB?.map Prod.snd |>.getD []).length + bu.pqspkB.length +
        bu.pqspkSig.length + m0.length + m1.length) ≤ q_cap) ∧
    (∀ u i bu m0 m1, ((authGame S).encQ (.sendNoOPK u i bu m0 m1)).length ≤ q_cap →
      9 * (bu.ikB.length + bu.spkB.length + bu.spkSig.length +
        (bu.opkB?.map Prod.snd |>.getD []).length + bu.pqspkB.length +
        bu.pqspkSig.length + m0.length + m1.length) ≤ q_cap) ∧
    (∀ k j o (m : PreKeyMsg), ((authGame S).encQ (.recvOPK k j o m)).length ≤ q_cap →
      9 * (m.hdr.ikAPk.length + m.hdr.ekAPk.length + m.hdr.kemCt.length +
        m.ephAPk.length + m.pqRatchetMsg.length + m.aeadCt.length) ≤ q_cap) ∧
    (∀ k j l (m : PreKeyMsg), ((authGame S).encQ (.recvNoOPK k j l m)).length ≤ q_cap →
      9 * (m.hdr.ikAPk.length + m.hdr.ekAPk.length + m.hdr.kemCt.length +
        m.ephAPk.length + m.pqRatchetMsg.length + m.aeadCt.length) ≤ q_cap) ∧
    (∀ sec, ((authGame S).encQ (.roQuery sec)).length ≤ q_cap → 9 * sec.length ≤ q_cap) ∧
    (∀ rk dh, ((authGame S).encQ (.roRootQuery rk dh)).length ≤ q_cap →
      9 * (rk.length + dh.length) ≤ q_cap) ∧
    (∀ sk, ((authGame S).encQ (.registerKey sk)).length ≤ q_cap → 9 * sk.length ≤ q_cap) := by
  have hBu : ∀ bu : PreKeyBundleInput,
      9 * (bu.ikB.length + bu.spkB.length + bu.spkSig.length +
        (bu.opkB?.map Prod.snd |>.getD []).length + bu.pqspkB.length +
        bu.pqspkSig.length) ≤ (BitCodec.encode bu).length := fun bu => by
    change _ ≤ (BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++ BitCodec.encode bu.spkB ++
      BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++ BitCodec.encode bu.pqspkId ++
      BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig).length
    have hopk : 9 * (bu.opkB?.map Prod.snd |>.getD []).length ≤
        (BitCodec.encode bu.opkB?).length := by
      cases bu.opkB? with
      | none => simp [Option.getD]
      | some p =>
        change 9 * p.2.length ≤ (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length
        rw [List.length_cons, List.length_append, encode_bytes_len p.2]; omega
    simp only [List.length_append, encode_bytes_len]; omega
  have hMsg : ∀ m : PreKeyMsg,
      9 * (m.hdr.ikAPk.length + m.hdr.ekAPk.length + m.hdr.kemCt.length +
        m.ephAPk.length + m.pqRatchetMsg.length + m.aeadCt.length) ≤
        (BitCodec.encode m).length := fun m => by
    change _ ≤ ((BitCodec.encode m.hdr.ikAPk ++ BitCodec.encode m.hdr.ekAPk ++
      BitCodec.encode m.hdr.spkId ++ BitCodec.encode m.hdr.opkId? ++
      BitCodec.encode m.hdr.pqspkId ++ BitCodec.encode m.hdr.kemCt) ++
      BitCodec.encode m.ephAPk ++ BitCodec.encode m.pqRatchetMsg ++
      BitCodec.encode m.aeadCt).length
    simp only [List.length_append, encode_bytes_len]; omega
  refine ⟨fun u i bu m0 m1 h => ?_, fun u i bu m0 m1 h => ?_,
    fun k j o m h => ?_, fun k j l m h => ?_,
    fun sec h => ?_, fun rk dh h => ?_, fun sk h => ?_⟩
  · change (BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
      BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ q_cap at h
    have hb := hBu bu
    simp only [List.length_append, encode_bytes_len] at h; omega
  · change (BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
      BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ q_cap at h
    have hb := hBu bu
    simp only [List.length_append, encode_bytes_len] at h; omega
  · change (BitCodec.encode (6 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
      BitCodec.encode o ++ BitCodec.encode m).length ≤ q_cap at h
    have hm := hMsg m
    simp only [List.length_append] at h; omega
  · change (BitCodec.encode (7 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
      BitCodec.encode l ++ BitCodec.encode m).length ≤ q_cap at h
    have hm := hMsg m
    simp only [List.length_append] at h; omega
  · change (BitCodec.encode (8 : ℕ) ++ BitCodec.encode sec).length ≤ q_cap at h
    rw [List.length_append, encode_bytes_len] at h; omega
  · change (BitCodec.encode (9 : ℕ) ++ BitCodec.encode rk ++ BitCodec.encode dh).length ≤ q_cap at h
    simp only [List.length_append, encode_bytes_len] at h; omega
  · change (BitCodec.encode (11 : ℕ) ++ BitCodec.encode sk).length ≤ q_cap at h
    rw [List.length_append, encode_bytes_len] at h; omega

@[expose] def hmQueryParams (S : Setup) (b : QueryBudget) (q_cap c0 c1 : Nat) :
    AuthQuery S → EvalParams
  | .sendOPK _ _ bu m0 m1 | .sendNoOPK _ _ bu m0 m1 =>
      { hmBaseParams S b q_cap c0 c1 with
        w1 := bu.ikB.length, w2 := m0.length, w3 := m1.length, w4 := 0 }
  | .recvOPK _ _ _ m | .recvNoOPK _ _ _ m =>
      { hmBaseParams S b q_cap c0 c1 with
        w1 := m.hdr.ikAPk.length, w2 := m.ephAPk.length,
        w3 := m.pqRatchetMsg.length, w4 := m.aeadCt.length }
  | _ => hmBaseParams S b q_cap c0 c1

private theorem vshpOK_sum_inl {P : EvalParams} {t1 t2 : Ty pqAtomicSig} {s1 s2 : VShp}
    (hw1 : wfShp t1 s1 = true) (hw2 : wfShp t2 s2 = true) {a : t1.denote}
    (ha : VShpOK P t1 a s1) : VShpOK P (.sum t1 t2) (.inl a) (.sum s1 s2) :=
  ⟨hw1, hw2, ha⟩

private theorem vshpOK_sum_inr {P : EvalParams} {t1 t2 : Ty pqAtomicSig} {s1 s2 : VShp}
    (hw1 : wfShp t1 s1 = true) (hw2 : wfShp t2 s2 = true) {b : t2.denote}
    (hb : VShpOK P t2 b s2) : VShpOK P (.sum t1 t2) (.inr b) (.sum s1 s2) :=
  ⟨hw1, hw2, hb⟩

private theorem vshpOK_nat32 {P : EvalParams} {n : Nat} (hn : n ≤ 4294967296) :
    VShpOK P .nat n nat32Shp := by
  dsimp only [VShpOK, nat32Shp]
  rw [Lin10.eval_const]
  exact hn

private theorem vshpOK_wfShp {P : EvalParams} :
    ∀ (t : Ty pqAtomicSig) (v : t.denote) (s : VShp),
      VShpOK P t v s → wfShp t s = true
  | .base b, _, s, h => by
    cases b <;> cases s <;> simp [VShpOK, wfShp, isFixedSortB] at h ⊢
  | .unit, _, s, h | .bool, _, s, h | .nat, _, s, h => by
    cases s <;> simp [VShpOK, wfShp] at h ⊢
  | .opt _, _, .opt _, h => h.1
  | .opt _, _, .bytes _, h | .opt _, _, .fixed, h | .opt _, _, .nat _, h
  | .opt _, _, .prod _ _, h | .opt _, _, .sum _ _, h | .opt _, _, .list _ _, h
  | .opt _, _, .tbl _, h => False.elim h
  | .prod t1 t2, v, .prod s1 s2, h =>
    (Bool.and_eq_true _ _).mpr ⟨vshpOK_wfShp t1 v.1 s1 h.1, vshpOK_wfShp t2 v.2 s2 h.2⟩
  | .prod _ _, _, .bytes _, h | .prod _ _, _, .fixed, h | .prod _ _, _, .nat _, h
  | .prod _ _, _, .opt _, h | .prod _ _, _, .sum _ _, h | .prod _ _, _, .list _ _, h
  | .prod _ _, _, .tbl _, h => False.elim h
  | .sum _ _, _, .sum _ _, h => (Bool.and_eq_true _ _).mpr ⟨h.1, h.2.1⟩
  | .sum _ _, _, .bytes _, h | .sum _ _, _, .fixed, h | .sum _ _, _, .nat _, h
  | .sum _ _, _, .opt _, h | .sum _ _, _, .prod _ _, h | .sum _ _, _, .list _ _, h
  | .sum _ _, _, .tbl _, h => False.elim h
  | .list _, _, .list _ _, h => h.1
  | .list _, _, .bytes _, h | .list _, _, .fixed, h | .list _, _, .nat _, h
  | .list _, _, .opt _, h | .list _, _, .prod _ _, h | .list _, _, .sum _ _, h
  | .list _, _, .tbl _, h => False.elim h
  | .tbl t, f, .tbl s, h => vshpOK_wfShp t (f 0) s (h 0)
  | .tbl _, _, .bytes _, h | .tbl _, _, .fixed, h | .tbl _, _, .nat _, h
  | .tbl _, _, .opt _, h | .tbl _, _, .prod _ _, h | .tbl _, _, .sum _ _, h
  | .tbl _, _, .list _ _, h => False.elim h

theorem hmQueryParams_props {S : Setup} {b : QueryBudget} {q_cap c0 c1 : Nat}
    (hS32 : SetupFits32 S) (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ q_cap) :
    let P := hmQueryParams S b q_cap c0 c1 t
    P.u0 = c0 ∧ P.u1 = c1 ∧ P.N0 = hmN0 S b ∧ P.W0 = q_cap / 9 ∧ P.r0 = 0 ∧ P.r1 = 0 ∧
    P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0 ∧
    VShpOK P (authCodec S).Q ((authCodec S).qenc t) qFullShp := by
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩ := hS32
  have hw := authQuery_wire_bytes_le (S := S) (q_cap := q_cap)
  cases t with
  | initPrin u =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, ?_⟩
    have hu : u.val ≤ 4294967296 := le_trans (le_of_lt u.isLt) hs1
    dsimp only [authCodec, authQT, authQenc, qFullShp]
    refine vshpOK_sum_inl (by decide) (by decide) ?_
    exact vshpOK_nat32 hu
  | corruptIK u =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, ?_⟩
    have hu : u.val ≤ 4294967296 := le_trans (le_of_lt u.isLt) hs1
    dsimp only [authCodec, authQT, authQenc, qFullShp]
    refine vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inl (by decide) (by decide) ?_)
    exact vshpOK_nat32 hu
  | genSPK u j =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, ?_⟩
    have hu : u.val ≤ 4294967296 := le_trans (le_of_lt u.isLt) hs1
    have hj : j.val ≤ 4294967296 := le_trans (le_of_lt j.isLt) hs2
    dsimp only [authCodec, authQT, authQenc, qFullShp]
    refine vshpOK_sum_inr (by decide) (by decide)
      (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inl (by decide) (by decide) ?_))
    exact ⟨vshpOK_nat32 hu, vshpOK_nat32 hj⟩
  | genOPK u j o =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, ?_⟩
    have hu : u.val ≤ 4294967296 := le_trans (le_of_lt u.isLt) hs1
    have hj : j.val ≤ 4294967296 := le_trans (le_of_lt j.isLt) hs2
    have ho : o.val ≤ 4294967296 := le_trans (le_of_lt o.isLt) hs3
    dsimp only [authCodec, authQT, authQenc, qFullShp]
    refine vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
      (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inl (by decide) (by decide) ?_)))
    exact ⟨vshpOK_nat32 hu, vshpOK_nat32 hj, vshpOK_nat32 ho⟩
  | sendOPK u i bu m0 m1 =>
    have hb := hw.1 u i bu m0 m1 hlen
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by dsimp [hmQueryParams, hmBaseParams]; omega, ?_⟩
    have hu : u.val ≤ 4294967296 := le_trans (le_of_lt u.isLt) hs1
    have hi : i.val ≤ 4294967296 := le_trans (le_of_lt i.isLt) hs5
    have hopk : VShpOK (hmQueryParams S b q_cap c0 c1 (.sendOPK u i bu m0 m1))
        (.opt (.prod (.base .pu32) (PB 32))) bu.opkB?
        (.opt (.prod .fixed (.bytes (Lin10.wireW 1)))) := by
      cases hop : bu.opkB? with
      | none => exact ⟨by decide, trivial⟩
      | some p =>
        simp only [hop, Option.map_some, Option.getD_some] at hb
        dsimp only [VShpOK, hmQueryParams, hmBaseParams, Lin10.eval, Lin10.wireW]
        exact ⟨by decide, rfl, by omega⟩
    dsimp only [authCodec, authQT, authQenc, qFullShp]
    refine vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
      (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
        (vshpOK_sum_inl (by decide) (by decide) ?_))))
    dsimp only [qSendArgShp, qSendBundleShp, bundleV, VShpOK,
      Lin10.eval, Lin10.const, Lin10.wire1, Lin10.wire2, Lin10.wire3, Lin10.wireW,
      hmQueryParams, hmBaseParams]
    exact ⟨vshpOK_nat32 hu, vshpOK_nat32 hi,
      ⟨by omega, rfl, by omega, by omega, hopk, rfl, by omega, by omega⟩,
      by omega, by omega⟩
  | sendNoOPK u i bu m0 m1 =>
    have hb := hw.2.1 u i bu m0 m1 hlen
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by dsimp [hmQueryParams, hmBaseParams]; omega, ?_⟩
    have hu : u.val ≤ 4294967296 := le_trans (le_of_lt u.isLt) hs1
    have hi : i.val ≤ 4294967296 := le_trans (le_of_lt i.isLt) hs6
    have hopk : VShpOK (hmQueryParams S b q_cap c0 c1 (.sendNoOPK u i bu m0 m1))
        (.opt (.prod (.base .pu32) (PB 32))) bu.opkB?
        (.opt (.prod .fixed (.bytes (Lin10.wireW 1)))) := by
      cases hop : bu.opkB? with
      | none => exact ⟨by decide, trivial⟩
      | some p =>
        simp only [hop, Option.map_some, Option.getD_some] at hb
        dsimp only [VShpOK, hmQueryParams, hmBaseParams, Lin10.eval, Lin10.wireW]
        exact ⟨by decide, rfl, by omega⟩
    dsimp only [authCodec, authQT, authQenc, qFullShp]
    refine vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
      (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
        (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inl (by decide) (by decide) ?_)))))
    dsimp only [qSendArgShp, qSendBundleShp, bundleV, VShpOK,
      Lin10.eval, Lin10.const, Lin10.wire1, Lin10.wire2, Lin10.wire3, Lin10.wireW,
      hmQueryParams, hmBaseParams]
    exact ⟨vshpOK_nat32 hu, vshpOK_nat32 hi,
      ⟨by omega, rfl, by omega, by omega, hopk, rfl, by omega, by omega⟩,
      by omega, by omega⟩
  | recvOPK k j o m =>
    have hm := hw.2.2.1 k j o m hlen
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by dsimp [hmQueryParams, hmBaseParams]; omega, ?_⟩
    have hk : k.val ≤ 4294967296 := le_trans (le_of_lt k.isLt) hs1
    have hj : j.val ≤ 4294967296 := le_trans (le_of_lt j.isLt) hs2
    have ho : o.val ≤ 4294967296 := le_trans (le_of_lt o.isLt) hs3
    have hopk : VShpOK (hmQueryParams S b q_cap c0 c1 (.recvOPK k j o m))
        (.opt (.base .pu32)) m.hdr.opkId? (.opt .fixed) := by
      cases m.hdr.opkId? with
      | none => exact ⟨by decide, trivial⟩
      | some _ => exact ⟨by decide, rfl⟩
    dsimp only [authCodec, authQT, authQenc, qFullShp]
    refine vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
      (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
        (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
          (vshpOK_sum_inl (by decide) (by decide) ?_))))))
    dsimp only [qRecvArgShp, qRecvMsgShp, qRecvHdrShp, preKeyMsgV, hdrV, VShpOK,
      Lin10.eval, Lin10.const, Lin10.wire1, Lin10.wire2, Lin10.wire3, Lin10.wire4,
      Lin10.wireW, hmQueryParams, hmBaseParams]
    exact ⟨vshpOK_nat32 hk, vshpOK_nat32 hj, vshpOK_nat32 ho,
      ⟨by omega, by omega, rfl, hopk, rfl, by omega⟩,
      by omega, by omega, by omega⟩
  | recvNoOPK k j l m =>
    have hm := hw.2.2.2.1 k j l m hlen
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by dsimp [hmQueryParams, hmBaseParams]; omega, ?_⟩
    have hk : k.val ≤ 4294967296 := le_trans (le_of_lt k.isLt) hs1
    have hj : j.val ≤ 4294967296 := le_trans (le_of_lt j.isLt) hs2
    have hl : l.val ≤ 4294967296 := le_trans (le_of_lt l.isLt) hs4
    have hopk : VShpOK (hmQueryParams S b q_cap c0 c1 (.recvNoOPK k j l m))
        (.opt (.base .pu32)) m.hdr.opkId? (.opt .fixed) := by
      cases m.hdr.opkId? with
      | none => exact ⟨by decide, trivial⟩
      | some _ => exact ⟨by decide, rfl⟩
    dsimp only [authCodec, authQT, authQenc, qFullShp]
    refine vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
      (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
        (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
          (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inl (by decide) (by decide) ?_)))))))
    dsimp only [qRecvArgShp, qRecvMsgShp, qRecvHdrShp, preKeyMsgV, hdrV, VShpOK,
      Lin10.eval, Lin10.const, Lin10.wire1, Lin10.wire2, Lin10.wire3, Lin10.wire4,
      Lin10.wireW, hmQueryParams, hmBaseParams]
    exact ⟨vshpOK_nat32 hk, vshpOK_nat32 hj, vshpOK_nat32 hl,
      ⟨by omega, by omega, rfl, hopk, rfl, by omega⟩,
      by omega, by omega, by omega⟩
  | roQuery sec =>
    have hs := hw.2.2.2.2.1 sec hlen
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, ?_⟩
    dsimp only [authCodec, authQT, authQenc, qFullShp]
    refine vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
      (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
        (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
          (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
            (vshpOK_sum_inl (by decide) (by decide) ?_))))))))
    dsimp only [VShpOK, Lin10.eval, Lin10.wireW, hmQueryParams, hmBaseParams]; omega
  | roRootQuery rk dh =>
    have hs := hw.2.2.2.2.2.1 rk dh hlen
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, ?_⟩
    dsimp only [authCodec, authQT, authQenc, qFullShp]
    refine vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
      (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
        (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
          (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
            (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inl (by decide) (by decide) ?_)))))))))
    dsimp only [VShpOK, Lin10.eval, Lin10.wireW, hmQueryParams, hmBaseParams]
    exact ⟨by omega, by omega⟩
  | revealDhSecrets =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, ?_⟩
    dsimp only [authCodec, authQT, authQenc, qFullShp]
    refine vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
      (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
        (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
          (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
            (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
              (vshpOK_sum_inl (by decide) (by decide) ?_))))))))))
    trivial
  | registerKey sk =>
    have hs := hw.2.2.2.2.2.2 sk hlen
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, ?_⟩
    dsimp only [authCodec, authQT, authQenc, qFullShp]
    refine vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
      (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
        (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
          (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
            (vshpOK_sum_inr (by decide) (by decide) (vshpOK_sum_inr (by decide) (by decide)
              (vshpOK_sum_inr (by decide) (by decide) ?_))))))))))
    dsimp only [VShpOK, Lin10.eval, Lin10.wireW, hmQueryParams, hmBaseParams]; omega

private theorem collapseW_le_P_respMax {P : EvalParams}
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0) (hW0 : P.W0 ≤ 116508)
    {l : Lin10} (hp : decide (l.a0 = 0 ∧ l.a1 = 0 ∧ l.bN = 0 ∧ l.m0 = 0 ∧ l.m1 = 0) = true) :
    l.eval P ≤ (Lin10.collapseW l).eval P_respMax := by
  refine le_trans (Lin10.eval_le_collapseW hW l) ?_
  simp only [decide_eq_true_eq] at hp
  obtain ⟨ha0, ha1, hbN, hm0, hm1⟩ := hp
  dsimp only [Lin10.collapseW, Lin10.eval, P_respMax]
  rw [ha0, ha1, hbN, hm0, hm1]
  have hm := Nat.mul_le_mul_left (Lin10.maxBw l + l.bW) hW0
  omega

private theorem enc_nat_le_12 (k : ℕ) (hk : k ≤ 11) : (BitCodec.encode k).length ≤ 12 := by
  have h1 := encode_nat_len_le k
  have h2 : Nat.log 2 (k + 1) < 4 := Nat.log_lt_of_lt_pow (by positivity) (by omega)
  omega

theorem encode_authRdec_le_respMaxBits {P : EvalParams}
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0) (hW0 : P.W0 ≤ 116508)
    (r : authRT.denote) (hno : NoDhSecretsAuth r)
    {rShp : VShp} (hpure : pureW0Shp rShp = true) (hv : VShpOK P authRT r rShp) :
    (BitCodec.encode (authRdec r)).length ≤ respMaxBits P_respMax rShp := by
  have hmax : ∀ (x a b : Nat), x ≤ Nat.max a b ↔ x ≤ a ∨ x ≤ b := by
    intro x a b; change x ≤ max a b ↔ x ≤ a ∨ x ≤ b; omega
  have hbL : ∀ {m : ℕ+} (x : (PB m).denote) {s : VShp},
      pureW0Shp s = true → VShpOK P (PB m) x s →
      (BitCodec.encode (x : Bytes)).length ≤ bBits P_respMax s := by
    intro m x s hp hx
    cases s with
    | bytes l =>
      dsimp only [pureW0Shp] at hp
      have hl := collapseW_le_P_respMax hW hW0 hp
      rw [encode_bytes_len]; dsimp only [VShpOK] at hx; dsimp only [bBits]; omega
    | fixed => simp [VShpOK, isFixedSortB] at hx
    | _ => exact False.elim hx
  have hwf := vshpOK_wfShp authRT r rShp hv
  rcases rShp with _ | _ | _ | _ | _ | ⟨s0, r1⟩ | _ | _ <;> try exact Bool.noConfusion hwf
  have hw1 : wfShp _ r1 = true := ((Bool.and_eq_true _ _).mp hwf).2
  rcases r1 with _ | _ | _ | _ | _ | ⟨s1p, r2⟩ | _ | _ <;> try exact Bool.noConfusion hw1
  have hw1p : wfShp _ s1p = true := ((Bool.and_eq_true _ _).mp hw1).1
  have hw2 : wfShp _ r2 = true := ((Bool.and_eq_true _ _).mp hw1).2
  rcases r2 with _ | _ | _ | _ | _ | ⟨s2, r3⟩ | _ | _ <;> try exact Bool.noConfusion hw2
  have hw3 : wfShp _ r3 = true := ((Bool.and_eq_true _ _).mp hw2).2
  rcases r3 with _ | _ | _ | _ | _ | ⟨s3p, r4⟩ | _ | _ <;> try exact Bool.noConfusion hw3
  have hw3p : wfShp _ s3p = true := ((Bool.and_eq_true _ _).mp hw3).1
  have hw4 : wfShp _ r4 = true := ((Bool.and_eq_true _ _).mp hw3).2
  rcases r4 with _ | _ | _ | _ | _ | ⟨s4, r5⟩ | _ | _ <;> try exact Bool.noConfusion hw4
  have hw5 : wfShp _ r5 = true := ((Bool.and_eq_true _ _).mp hw4).2
  rcases r5 with _ | _ | _ | _ | _ | ⟨s5, r6⟩ | _ | _ <;> try exact Bool.noConfusion hw5
  have hw6 : wfShp _ r6 = true := ((Bool.and_eq_true _ _).mp hw5).2
  rcases r6 with _ | _ | _ | _ | _ | ⟨s6p, r7⟩ | _ | _ <;> try exact Bool.noConfusion hw6
  have hw6p : wfShp _ s6p = true := ((Bool.and_eq_true _ _).mp hw6).1
  have hw7 : wfShp _ r7 = true := ((Bool.and_eq_true _ _).mp hw6).2
  rcases r7 with _ | _ | _ | _ | _ | ⟨s7, r8⟩ | _ | _ <;> try exact Bool.noConfusion hw7
  have hw8 : wfShp _ r8 = true := ((Bool.and_eq_true _ _).mp hw7).2
  rcases r8 with _ | _ | _ | _ | _ | ⟨s8p, r9⟩ | _ | _ <;> try exact Bool.noConfusion hw8
  have hw8p : wfShp _ s8p = true := ((Bool.and_eq_true _ _).mp hw8).1
  have hw9 : wfShp _ r9 = true := ((Bool.and_eq_true _ _).mp hw8).2
  rcases r9 with _ | _ | _ | _ | _ | ⟨s9, r10⟩ | _ | _ <;> try exact Bool.noConfusion hw9
  have hw10 : wfShp _ r10 = true := ((Bool.and_eq_true _ _).mp hw9).2
  rcases r10 with _ | _ | _ | _ | _ | ⟨s10p, s11⟩ | _ | _ <;> try exact Bool.noConfusion hw10
  have hw10p : wfShp _ s10p = true := ((Bool.and_eq_true _ _).mp hw10).1
  rcases s1p with _ | _ | _ | _ | ⟨s1a, s1b⟩ | _ | _ | _ <;> try exact Bool.noConfusion hw1p
  rcases s3p with _ | _ | _ | _ | ⟨s3a, s3b⟩ | _ | _ | _ <;> try exact Bool.noConfusion hw3p
  rcases s6p with _ | _ | _ | _ | ⟨s6dk, s6r1⟩ | _ | _ | _ <;> try exact Bool.noConfusion hw6p
  have hw6r1 : wfShp _ s6r1 = true := ((Bool.and_eq_true _ _).mp hw6p).2
  rcases s6r1 with _ | _ | _ | _ | ⟨s6rk, s6r2⟩ | _ | _ | _ <;> try exact Bool.noConfusion hw6r1
  have hw6r2 : wfShp _ s6r2 = true := ((Bool.and_eq_true _ _).mp hw6r1).2
  rcases s6r2 with _ | _ | _ | _ | ⟨s6ck, s6m⟩ | _ | _ | _ <;> try exact Bool.noConfusion hw6r2
  rcases s8p with _ | _ | _ | _ | ⟨s8dk, s8r1⟩ | _ | _ | _ <;> try exact Bool.noConfusion hw8p
  have hw8r1 : wfShp _ s8r1 = true := ((Bool.and_eq_true _ _).mp hw8p).2
  rcases s8r1 with _ | _ | _ | _ | ⟨s8rk, s8r2⟩ | _ | _ | _ <;> try exact Bool.noConfusion hw8r1
  have hw8r2 : wfShp _ s8r2 = true := ((Bool.and_eq_true _ _).mp hw8r1).2
  rcases s8r2 with _ | _ | _ | _ | ⟨s8ck, s8pt⟩ | _ | _ | _ <;> try exact Bool.noConfusion hw8r2
  rcases s10p with _ | _ | _ | _ | ⟨s10a, s10b⟩ | _ | _ | _ <;> try exact Bool.noConfusion hw10p
  simp only [pureW0Shp, Bool.and_eq_true] at hpure
  dsimp only [respMaxBits]
  have hpkm : ∀ (m : _root_.SignalPqxdh.Costed.preKeyMsgT.denote) (sm : VShp),
      pureW0Shp sm = true → VShpOK P _root_.SignalPqxdh.Costed.preKeyMsgT m sm →
      (BitCodec.encode (preKeyMsgOfV m)).length ≤ pkmBits P_respMax sm := by
    intro m sm hpm hvm
    have hwm := vshpOK_wfShp _root_.SignalPqxdh.Costed.preKeyMsgT m sm hvm
    rcases sm with _ | _ | _ | _ | ⟨sh, smr1⟩ | _ | _ | _ <;> try exact Bool.noConfusion hwm
    have hwh : wfShp _ sh = true := ((Bool.and_eq_true _ _).mp hwm).1
    have hwmr1 : wfShp _ smr1 = true := ((Bool.and_eq_true _ _).mp hwm).2
    rcases smr1 with _ | _ | _ | _ | ⟨sm1, smr2⟩ | _ | _ | _ <;> try exact Bool.noConfusion hwmr1
    have hwmr2 : wfShp _ smr2 = true := ((Bool.and_eq_true _ _).mp hwmr1).2
    rcases smr2 with _ | _ | _ | _ | ⟨sm2, sm3⟩ | _ | _ | _ <;> try exact Bool.noConfusion hwmr2
    rcases sh with _ | _ | _ | _ | ⟨h1, hr1⟩ | _ | _ | _ <;> try exact Bool.noConfusion hwh
    have hwhr1 : wfShp _ hr1 = true := ((Bool.and_eq_true _ _).mp hwh).2
    rcases hr1 with _ | _ | _ | _ | ⟨h2, hr2⟩ | _ | _ | _ <;> try exact Bool.noConfusion hwhr1
    have hwhr2 : wfShp _ hr2 = true := ((Bool.and_eq_true _ _).mp hwhr1).2
    rcases hr2 with _ | _ | _ | _ | ⟨h3, hr3⟩ | _ | _ | _ <;> try exact Bool.noConfusion hwhr2
    have hwhr3 : wfShp _ hr3 = true := ((Bool.and_eq_true _ _).mp hwhr2).2
    rcases hr3 with _ | _ | _ | _ | ⟨h4, hr4⟩ | _ | _ | _ <;> try exact Bool.noConfusion hwhr3
    have hwhr4 : wfShp _ hr4 = true := ((Bool.and_eq_true _ _).mp hwhr3).2
    rcases hr4 with _ | _ | _ | _ | ⟨h5, h6⟩ | _ | _ | _ <;> try exact Bool.noConfusion hwhr4
    simp only [pureW0Shp, Bool.and_eq_true] at hpm
    have e1 := hbL m.1.1 hpm.1.1 hvm.1.1
    have e2 := hbL m.1.2.1 hpm.1.2.1 hvm.1.2.1
    have e6 := hbL m.1.2.2.2.2.2 hpm.1.2.2.2.2.2 hvm.1.2.2.2.2.2
    have em1 := hbL m.2.1 hpm.2.1 hvm.2.1
    have em2 := hbL m.2.2.1 hpm.2.2.1 hvm.2.2.1
    have em3 := hbL m.2.2.2 hpm.2.2.2 hvm.2.2.2
    have u3 := encode_uint32_pqxdh_len m.1.2.2.1
    have u5 := encode_uint32_pqxdh_len m.1.2.2.2.2.1
    have u4 : (BitCodec.encode (m.1.2.2.2.1 : Option UInt32)).length ≤ 33 := by
      rcases m.1.2.2.2.1 with _ | u
      · simp [BitCodec.encode]
      · change (true :: BitCodec.encode u).length ≤ 33
        rw [List.length_cons, encode_uint32_pqxdh_len]
    change ((BitCodec.encode (m.1.1 : Bytes) ++ BitCodec.encode (m.1.2.1 : Bytes) ++
      BitCodec.encode (m.1.2.2.1 : UInt32) ++ BitCodec.encode (m.1.2.2.2.1 : Option UInt32) ++
      BitCodec.encode (m.1.2.2.2.2.1 : UInt32) ++ BitCodec.encode (m.1.2.2.2.2.2 : Bytes)) ++
      BitCodec.encode (m.2.1 : Bytes) ++ BitCodec.encode (m.2.2.1 : Bytes) ++
      BitCodec.encode (m.2.2.2 : Bytes)).length ≤ _
    dsimp only [pkmBits, hdrBits]
    simp only [List.length_append]; omega
  have hdrk : ∀ (dk : (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty)).denote) (sd : VShp),
      pureW0Shp sd = true → VShpOK P _ dk sd →
      (BitCodec.encode (drKeyOfV dk)).length ≤ drkBits P_respMax sd := by
    intro dk sd hpd hvd
    have hwd := vshpOK_wfShp _ dk sd hvd
    rcases sd with _ | _ | _ | _ | ⟨d1, dr1⟩ | _ | _ | _ <;> try exact Bool.noConfusion hwd
    have hwdr1 : wfShp _ dr1 = true := ((Bool.and_eq_true _ _).mp hwd).2
    rcases dr1 with _ | _ | _ | _ | ⟨d2, d3⟩ | _ | _ | _ <;> try exact Bool.noConfusion hwdr1
    simp only [pureW0Shp, Bool.and_eq_true] at hpd
    have e1 := hbL dk.1 hpd.1 hvd.1
    have e2 := hbL dk.2.1 hpd.2.1 hvd.2.1
    have e3 := hbL dk.2.2 hpd.2.2 hvd.2.2
    change (BitCodec.encode (dk.1 : Bytes) ++ BitCodec.encode (dk.2.1 : Bytes) ++
      BitCodec.encode (dk.2.2 : Bytes)).length ≤ _
    dsimp only [drkBits]; simp only [List.length_append]; omega
  rcases r with ⟨⟩ | r
  · have ht := enc_nat_le_12 0 (by decide)
    change (BitCodec.encode (0 : Nat)).length ≤ _
    simp only [hmax]; omega
  obtain ⟨_, hpure⟩ := hpure; have hv := hv.2.2
  rcases r with ⟨ik, s⟩ | r
  · obtain ⟨⟨hp1, hp2⟩, _⟩ := hpure
    have ht := enc_nat_le_12 1 (by decide)
    have e1 := hbL ik hp1 hv.2.2.1
    have e2 := hbL s hp2 hv.2.2.2
    change (BitCodec.encode (1 : Nat) ++ BitCodec.encode (ik : Bytes) ++
      BitCodec.encode (s : Bytes)).length ≤ _
    simp only [List.length_append, hmax]; omega
  obtain ⟨_, hpure⟩ := hpure; have hv := hv.2.2
  rcases r with pk | r
  · obtain ⟨hp1, _⟩ := hpure
    have ht := enc_nat_le_12 2 (by decide)
    have e1 := hbL pk hp1 hv.2.2
    change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (pk : Bytes)).length ≤ _
    simp only [List.length_append, hmax]; omega
  obtain ⟨_, hpure⟩ := hpure; have hv := hv.2.2
  rcases r with ⟨ik, s⟩ | r
  · obtain ⟨⟨hp1, hp2⟩, _⟩ := hpure
    have ht := enc_nat_le_12 3 (by decide)
    have e1 := hbL ik hp1 hv.2.2.1
    have e2 := hbL s hp2 hv.2.2.2
    change (BitCodec.encode (3 : Nat) ++ BitCodec.encode (ik : Bytes) ++
      BitCodec.encode (s : Bytes)).length ≤ _
    simp only [List.length_append, hmax]; omega
  obtain ⟨_, hpure⟩ := hpure; have hv := hv.2.2
  rcases r with bnd | r
  · obtain ⟨hpb, _⟩ := hpure
    have ht := enc_nat_le_12 4 (by decide)
    have hvb := hv.2.2
    have hwb := vshpOK_wfShp _ bnd s4 hvb
    rcases s4 with _ | _ | _ | _ | ⟨b1, br1⟩ | _ | _ | _ <;> try exact Bool.noConfusion hwb
    have hwbr1 : wfShp _ br1 = true := ((Bool.and_eq_true _ _).mp hwb).2
    rcases br1 with _ | _ | _ | _ | ⟨b2, br2⟩ | _ | _ | _ <;> try exact Bool.noConfusion hwbr1
    have hwbr2 : wfShp _ br2 = true := ((Bool.and_eq_true _ _).mp hwbr1).2
    rcases br2 with _ | _ | _ | _ | ⟨b3, br3⟩ | _ | _ | _ <;> try exact Bool.noConfusion hwbr2
    have hwbr3 : wfShp _ br3 = true := ((Bool.and_eq_true _ _).mp hwbr2).2
    rcases br3 with _ | _ | _ | _ | ⟨b4, br4⟩ | _ | _ | _ <;> try exact Bool.noConfusion hwbr3
    have hwbr4 : wfShp _ br4 = true := ((Bool.and_eq_true _ _).mp hwbr3).2
    rcases br4 with _ | _ | _ | _ | ⟨b5, br5⟩ | _ | _ | _ <;> try exact Bool.noConfusion hwbr4
    have hwb5 : wfShp _ b5 = true := ((Bool.and_eq_true _ _).mp hwbr4).1
    have hwbr5 : wfShp _ br5 = true := ((Bool.and_eq_true _ _).mp hwbr4).2
    rcases br5 with _ | _ | _ | _ | ⟨b6, br6⟩ | _ | _ | _ <;> try exact Bool.noConfusion hwbr5
    have hwbr6 : wfShp _ br6 = true := ((Bool.and_eq_true _ _).mp hwbr5).2
    rcases br6 with _ | _ | _ | _ | ⟨b7, b8⟩ | _ | _ | _ <;> try exact Bool.noConfusion hwbr6
    rcases b5 with _ | _ | _ | b5i | _ | _ | _ | _ <;> try exact Bool.noConfusion hwb5
    rcases b5i with _ | _ | _ | _ | ⟨b5u, b5s⟩ | _ | _ | _ <;> try exact Bool.noConfusion hwb5
    simp only [pureW0Shp, Bool.and_eq_true] at hpb
    have e1 := hbL bnd.1 hpb.1 hvb.1
    have e3 := hbL bnd.2.2.1 hpb.2.2.1 hvb.2.2.1
    have e4 := hbL bnd.2.2.2.1 hpb.2.2.2.1 hvb.2.2.2.1
    have e7 := hbL bnd.2.2.2.2.2.2.1 hpb.2.2.2.2.2.2.1 hvb.2.2.2.2.2.2.1
    have e8 := hbL bnd.2.2.2.2.2.2.2 hpb.2.2.2.2.2.2.2 hvb.2.2.2.2.2.2.2
    have u2 := encode_uint32_pqxdh_len bnd.2.1
    have u6 := encode_uint32_pqxdh_len bnd.2.2.2.2.2.1
    let bo := _root_.ReductionDsl.bundleOfV (ℓ := 0) (Pt := Empty) bnd
    have e5 : (BitCodec.encode bo.opkB?).length ≤ 33 + bBits P_respMax b5s := by
      dsimp only [bo, _root_.ReductionDsl.bundleOfV]
      rcases hop : bnd.2.2.2.2.1 with _ | ⟨uid, o⟩
      · change [false].length ≤ _; simp only [List.length_cons, List.length_nil]; omega
      · have hvo := hvb.2.2.2.2.1.2
        rw [hop] at hvo
        have ho := hbL o hpb.2.2.2.2.1.2 hvo.2
        change (true :: (BitCodec.encode (uid : UInt32) ++ BitCodec.encode (o : Bytes))).length ≤ _
        rw [List.length_cons, List.length_append, encode_uint32_pqxdh_len]; omega
    change (BitCodec.encode (4 : Nat) ++ (BitCodec.encode bo.ikB ++
      BitCodec.encode bo.spkId ++ BitCodec.encode bo.spkB ++
      BitCodec.encode bo.spkSig ++ BitCodec.encode bo.opkB? ++
      BitCodec.encode bo.pqspkId ++ BitCodec.encode bo.pqspkB ++
      BitCodec.encode bo.pqspkSig)).length ≤ _
    dsimp only [bundleBits, optU32BBits]
    simp only [List.length_append, hmax]
    dsimp only [bo, _root_.ReductionDsl.bundleOfV] at e1 e3 e4 e5 e7 e8 u2 u6 ⊢
    omega
  obtain ⟨_, hpure⟩ := hpure; have hv := hv.2.2
  rcases r with msg | r
  · obtain ⟨hpm, _⟩ := hpure
    have ht := enc_nat_le_12 5 (by decide)
    have em := hpkm msg s5 hpm hv.2.2
    change (BitCodec.encode (5 : Nat) ++ BitCodec.encode (preKeyMsgOfV msg)).length ≤ _
    simp only [List.length_append, hmax]; omega
  obtain ⟨_, hpure⟩ := hpure; have hv := hv.2.2
  rcases r with ⟨dk, rk, ck, msg⟩ | r
  · obtain ⟨⟨hpdk, hprk, hpck, hpm⟩, _⟩ := hpure
    have ht := enc_nat_le_12 6 (by decide)
    have hv6 := hv.2.2
    have edk := hdrk dk s6dk hpdk hv6.1
    have erk := hbL rk hprk hv6.2.1
    have eck := hbL ck hpck hv6.2.2.1
    have em := hpkm msg s6m hpm hv6.2.2.2
    change (BitCodec.encode (6 : Nat) ++ BitCodec.encode (drKeyOfV dk) ++
      BitCodec.encode (rk : Bytes) ++ BitCodec.encode (ck : Bytes) ++
      BitCodec.encode (preKeyMsgOfV msg)).length ≤ _
    simp only [List.length_append, hmax]; omega
  obtain ⟨_, hpure⟩ := hpure; have hv := hv.2.2
  rcases r with ⟨⟩ | r
  · have ht := enc_nat_le_12 7 (by decide)
    change (BitCodec.encode (7 : Nat)).length ≤ _
    simp only [hmax]; omega
  obtain ⟨_, hpure⟩ := hpure; have hv := hv.2.2
  rcases r with ⟨dk, rk, ck, pt⟩ | r
  · obtain ⟨⟨hpdk, hprk, hpck, hppt⟩, _⟩ := hpure
    have ht := enc_nat_le_12 8 (by decide)
    have hv8 := hv.2.2
    have edk := hdrk dk s8dk hpdk hv8.1
    have erk := hbL rk hprk hv8.2.1
    have eck := hbL ck hpck hv8.2.2.1
    have ept := hbL pt hppt hv8.2.2.2
    change (BitCodec.encode (8 : Nat) ++ BitCodec.encode (drKeyOfV dk) ++
      BitCodec.encode (rk : Bytes) ++ BitCodec.encode (ck : Bytes) ++
      BitCodec.encode (pt : Bytes)).length ≤ _
    simp only [List.length_append, hmax]; omega
  obtain ⟨_, hpure⟩ := hpure; have hv := hv.2.2
  rcases r with dk | r
  · obtain ⟨hpdk, _⟩ := hpure
    have ht := enc_nat_le_12 9 (by decide)
    have edk := hdrk dk s9 hpdk hv.2.2
    change (BitCodec.encode (9 : Nat) ++ BitCodec.encode (drKeyOfV dk)).length ≤ _
    simp only [List.length_append, hmax]; omega
  obtain ⟨_, hpure⟩ := hpure; have hv := hv.2.2
  rcases r with ⟨rk, ck⟩ | _
  · obtain ⟨⟨hprk, hpck⟩, _⟩ := hpure
    have ht := enc_nat_le_12 10 (by decide)
    have hv10 := hv.2.2
    have e1 := hbL rk hprk hv10.1
    have e2 := hbL ck hpck hv10.2
    change (BitCodec.encode (10 : Nat) ++ BitCodec.encode (rk : Bytes) ++
      BitCodec.encode (ck : Bytes)).length ≤ _
    simp only [List.length_append, hmax]; omega
  · exact False.elim hno

theorem queryArgOK_to_authHmDomShort {B_fix B_mk B_dom B_ad B_arg : Nat}
    (hdom : B_dom ≤ 2 ^ 17) (g : pqPrfHmacIface.Tag) (x : (pqPrfHmacIface.dom g).denote)
    (hq : QueryArgOK B_fix B_mk B_dom B_ad B_arg g x) :
    AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x := by
  rcases g with (t0 | fm) | _
  · trivial
  · cases fm with
    | spqrInitSend _ _ => exact ⟨hq.1, hq.2⟩
    | spqrInitRecv _ _ => exact ⟨hq.1, le_trans hq.2.1 hdom⟩
    | aeadEnc _ _ _ => exact le_trans hq.2.2.2.2.2.1 hdom
    | aeadDec _ _ _ => exact le_trans hq.2.2.2.2.2.1 hdom
    | _ => trivial
  · trivial

theorem queryArgOK_to_auHmShortDom {B_fix B_mk B_dom B_ad B_arg : Nat}
    (hmk : B_mk ≤ 16384) (hdom : B_dom ≤ 131072) (had : B_ad ≤ 180000)
    (g : pqPrfHmacIface.Tag) (x : (pqPrfHmacIface.dom g).denote)
    (hq : QueryArgOK B_fix B_mk B_dom B_ad B_arg g x) :
    AuHmShortDom g x := by
  rcases g with (t0 | fm) | _
  · trivial
  · cases fm with
    | spqrInitSend _ _ => exact ⟨hq.1, hq.2⟩
    | spqrInitRecv _ _ => exact ⟨hq.1, le_trans hq.2.1 hdom⟩
    | aeadEnc _ _ _ =>
        exact ⟨le_trans hq.1 hmk, le_trans hq.2.1 hmk, le_trans hq.2.2.1 hmk,
          le_trans hq.2.2.2.1 had, le_trans hq.2.2.2.2.2.1 hdom⟩
    | aeadDec _ _ _ =>
        exact ⟨le_trans hq.1 hmk, le_trans hq.2.1 hmk, le_trans hq.2.2.1 hmk,
          le_trans hq.2.2.2.1 had, le_trans hq.2.2.2.2.2.1 hdom⟩
    | _ => trivial
  · trivial

private theorem prfHmac_cod_noDh (g : pqPrfHmacIface.Tag) :
    containsDhSecretsB (pqPrfHmacIface.cod g) = false := by
  rcases g with (t | t) | _
  · cases t <;> rfl
  · cases t <;> rfl
  · rfl

theorem canonHandle_noDhSecrets (S : Setup) (b : QueryBudget)
    (s : HmFullStTy.denote) (q : (authCodec S).Q.denote)
    (v : ((authCodec S).R.denote × HmFullStTy.denote))
    (hv : v ∈ gsupp pqPrfHmacIface hmWorstAns
      (wireEval (canonPrfHmacC tightWidths (prfHmac1KeyKindProgH S b).handle)
        (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth v.1 := by
  have hEnv : EnvAvoidsDh (.cons s (.cons q .nil)) :=
    ⟨avoidsDhSecrets_of_not_contains _ rfl s,
     avoidsDhSecrets_of_not_contains _ rfl q, trivial⟩
  have hv0 : v ∈ gsupp pqPrfHmacIface hmWorstAns
      (wireEval (prfHmac1KeyKindProgH S b).handle (.cons s (.cons q .nil))) :=
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach.gsupp_canonPrfHmacC_nativeAnsAG
      tightWidths
      (fun t => by
        rcases t with t0 | fm
        · cases t0 <;> exact le_rfl
        · cases fm <;> exact le_rfl)
      (fun _ => le_rfl)
      (prfHmac1KeyKindProgH S b).handle
      (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst.hmH_inRange S b).handle
      (.cons s (.cons q .nil)) hv
  have hAv := compNoDhB_sound
    (fun s0 => by cases s0 with | bool => rfl | index _ => rfl | base bs => cases bs <;> rfl)
    prfHmac_cod_noDh hmWorstAns (prfHmac1KeyKindProgH S b).handle
    (.cons s (.cons q .nil)) hEnv (hmH_noDh_handle S b) v hv0
  exact noDhSecretsAuth_of_avoidsDh v.1 hAv.2.1

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynArgs
