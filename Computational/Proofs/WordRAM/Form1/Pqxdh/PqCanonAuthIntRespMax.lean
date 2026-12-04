/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach -- proof-setup: allow-public-import

/-!
# Worst-Case Encoded Response Bit-Length Certificates for `Auth.int` (`PqCanonAuthIntRespMax`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntRespMax

open _root_.ReductionDsl (Comp Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfHmacC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (B_ad_worst B_byte0
  EvalParams Lin10 VShp evalCompShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound (evalCompShp_canonPrfHmacC
  queriesInTightB queriesIn_of_queriesInTightB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach (B_dom0 B_mk0 HmFullStTy
  L_list0 N_nat0 checkArmB hmArm1 hmArm10 hmArm11 hmArm12 hmArm2 hmArm3 hmArm4 hmArm5 hmArm6
  hmArm7 hmArm8 hmArm9 hmArms_queriesInTightB hmArms_raw_worst_ok intFpSt nat32Shp qFullShp
  qRecvArgShp qSendArgShp)

@[expose] def bBits (P : EvalParams) : VShp → Nat
  | .bytes l => 9 * (Lin10.collapseW l).eval P + 1
  | _ => 1073741824

@[expose] def optU32BBits (P : EvalParams) : VShp → Nat
  | .opt (.prod _ s) => 33 + bBits P s
  | _ => 1073741824

@[expose] def bundleBits (P : EvalParams) : VShp → Nat
  | .prod s1 (.prod _ (.prod s3 (.prod s4 (.prod s5 (.prod _ (.prod s7 s8)))))) =>
      bBits P s1 + 32 + bBits P s3 + bBits P s4 + optU32BBits P s5 + 32 + bBits P s7 + bBits P s8
  | _ => 1073741824

@[expose] def hdrBits (P : EvalParams) : VShp → Nat
  | .prod s1 (.prod s2 (.prod _ (.prod _ (.prod _ s6)))) =>
      bBits P s1 + bBits P s2 + 32 + 33 + 32 + bBits P s6
  | _ => 1073741824

@[expose] def pkmBits (P : EvalParams) : VShp → Nat
  | .prod sh (.prod s1 (.prod s2 s3)) =>
      hdrBits P sh + bBits P s1 + bBits P s2 + bBits P s3
  | _ => 1073741824

@[expose] def drkBits (P : EvalParams) : VShp → Nat
  | .prod s1 (.prod s2 s3) => bBits P s1 + bBits P s2 + bBits P s3
  | _ => 1073741824

@[expose] def respMaxBits (P : EvalParams) : VShp → Nat
  | .sum _ (.sum (.prod s1a s1b) (.sum s2 (.sum (.prod s3a s3b)
    (.sum s4 (.sum s5 (.sum (.prod s6dk (.prod s6rk (.prod s6ck s6m)))
    (.sum _ (.sum (.prod s8dk (.prod s8rk (.prod s8ck s8pt)))
    (.sum s9 (.sum (.prod s10a s10b) _)))))))))) =>
      Nat.max 12
      (Nat.max (12 + bBits P s1a + bBits P s1b)
      (Nat.max (12 + bBits P s2)
      (Nat.max (12 + bBits P s3a + bBits P s3b)
      (Nat.max (12 + bundleBits P s4)
      (Nat.max (12 + pkmBits P s5)
      (Nat.max (12 + drkBits P s6dk + bBits P s6rk + bBits P s6ck + pkmBits P s6m)
      (Nat.max 12
      (Nat.max (12 + drkBits P s8dk + bBits P s8rk + bBits P s8ck + bBits P s8pt)
      (Nat.max (12 + drkBits P s9)
        (12 + bBits P s10a + bBits P s10b))))))))))
  | _ => 1073741824

@[expose] def P_respMax : EvalParams :=
  { u0 := 0, u1 := 0, N0 := 0, w1 := 0, w2 := 0, w3 := 0, w4 := 0, W0 := 116508, r0 := 0, r1 := 0 }

@[expose] def pureW0Shp : VShp → Bool
  | .fixed => true
  | .bytes l | .nat l => decide (l.a0 = 0 ∧ l.a1 = 0 ∧ l.bN = 0 ∧ l.m0 = 0 ∧ l.m1 = 0)
  | .opt s | .tbl s => pureW0Shp s
  | .list l s =>
      decide (l.a0 = 0 ∧ l.a1 = 0 ∧ l.bN = 0 ∧ l.m0 = 0 ∧ l.m1 = 0) && pureW0Shp s
  | .prod s1 s2 | .sum s1 s2 => pureW0Shp s1 && pureW0Shp s2

/-- Single-pass GMP `Nat.ble` response shape checker (avoids `let`-duplicating `evalCompShp`
or reducing `Nat.decLe`/`Nat.max` in the kernel). -/
@[expose] def checkRespShpB (cap : Nat) (rShp : VShp) : Bool :=
  match rShp with
  | .sum s0 (.sum (.prod s1a s1b) (.sum s2 (.sum (.prod s3a s3b)
    (.sum s4 (.sum s5 (.sum (.prod s6dk (.prod s6rk (.prod s6ck s6m)))
    (.sum s7 (.sum (.prod s8dk (.prod s8rk (.prod s8ck s8pt)))
    (.sum s9 (.sum (.prod s10a s10b) s11)))))))))) =>
      pureW0Shp s0 && pureW0Shp s1a && pureW0Shp s1b && pureW0Shp s2 &&
      pureW0Shp s3a && pureW0Shp s3b && pureW0Shp s4 && pureW0Shp s5 &&
      pureW0Shp s6dk && pureW0Shp s6rk && pureW0Shp s6ck && pureW0Shp s6m &&
      pureW0Shp s7 && pureW0Shp s8dk && pureW0Shp s8rk && pureW0Shp s8ck && pureW0Shp s8pt &&
      pureW0Shp s9 && pureW0Shp s10a && pureW0Shp s10b && pureW0Shp s11 &&
      Nat.ble 12 cap &&
      Nat.ble (12 + bBits P_respMax s1a + bBits P_respMax s1b) cap &&
      Nat.ble (12 + bBits P_respMax s2) cap &&
      Nat.ble (12 + bBits P_respMax s3a + bBits P_respMax s3b) cap &&
      Nat.ble (12 + bundleBits P_respMax s4) cap &&
      Nat.ble (12 + pkmBits P_respMax s5) cap &&
      Nat.ble (12 + drkBits P_respMax s6dk + bBits P_respMax s6rk + bBits P_respMax s6ck +
        pkmBits P_respMax s6m) cap &&
      Nat.ble (12 + drkBits P_respMax s8dk + bBits P_respMax s8rk + bBits P_respMax s8ck +
        bBits P_respMax s8pt) cap &&
      Nat.ble (12 + drkBits P_respMax s9) cap &&
      Nat.ble (12 + bBits P_respMax s10a + bBits P_respMax s10b) cap
  | _ => false

theorem checkRespShpB_sound {cap : Nat} {rShp : VShp} (h : checkRespShpB cap rShp = true) :
    pureW0Shp rShp = true ∧ respMaxBits P_respMax rShp ≤ cap := by
  unfold checkRespShpB at h
  split at h
  · simp only [Bool.and_eq_true, Nat.ble_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, b0⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b8⟩, b9⟩, b10⟩
    refine ⟨?_, ?_⟩
    · simp only [pureW0Shp, Bool.and_eq_true]
      tauto
    · simp only [respMaxBits, Nat.max_le]
      exact ⟨b0, b1, b2, b3, b4, b5, b6, b0, b8, b9, b10⟩
  · exact Bool.noConfusion h

@[expose] def checkArmRespB (cap : Nat) (argShp : VShp) {argT : Ty pqAtomicSig} {S : Setup}
    (c : Comp pqAtomicOps pqPrfHmacIface [argT, HmFullStTy, (authCodec S).Q]
      (.prod (authCodec S).R HmFullStTy)) : Bool :=
  match (evalCompShp false .worst B_byte0 B_mk0 B_dom0 B_ad_worst B_byte0
      L_list0 N_nat0 [argShp, intFpSt, qFullShp] c).2 with
  | .prod rShp _ => checkRespShpB cap rShp
  | _ => false

private theorem checkArmRespB_canon {cap : Nat} {argShp stOut : VShp} {B_resp : Lin10}
    {argT : Ty pqAtomicSig} {S : Setup}
    {c : Comp pqAtomicOps pqPrfHmacIface [argT, HmFullStTy, (authCodec S).Q]
      (.prod (authCodec S).R HmFullStTy)}
    (hq : queriesInTightB c = true)
    (hArm : checkArmB .worst B_byte0 B_ad_worst intFpSt stOut B_resp argShp c = true)
    (hok : checkArmRespB cap argShp c = true) :
    checkArmRespB cap argShp (canonPrfHmacC tightWidths c) = true := by
  have h1 : (evalCompShp false .worst B_byte0 B_mk0 B_dom0 B_ad_worst B_byte0 L_list0 N_nat0
      [argShp, intFpSt, qFullShp] c).1 = true := by
    dsimp only [checkArmB] at hArm
    split at hArm
    · simp only [Bool.and_eq_true] at hArm; exact hArm.1.1
    · exact Bool.noConfusion hArm
  have hEq := evalCompShp_canonPrfHmacC tightWidths (Or.inl rfl) c false [argShp, intFpSt, qFullShp]
    (queriesIn_of_queriesInTightB c hq) h1
  dsimp only [checkArmRespB] at hok ⊢
  rwa [hEq]

private theorem hmArms_light_raw_respMax_ok (S : Setup) (F : AuthKindFuels) :
    checkArmRespB 67108864 nat32Shp (hmArm1 S F) = true ∧
    checkArmRespB 67108864 nat32Shp (hmArm2 S F) = true ∧
    checkArmRespB 67108864 (.prod nat32Shp nat32Shp) (hmArm3 S F) = true ∧
    checkArmRespB 67108864 (.prod nat32Shp (.prod nat32Shp nat32Shp)) (hmArm4 S F) = true ∧
    checkArmRespB 3000 (.bytes (Lin10.wireW 1)) (hmArm9 S F) = true ∧
    checkArmRespB 3000 (.prod (.bytes (Lin10.wireW 1)) (.bytes (Lin10.wireW 1))) (hmArm10 S F) = true ∧
    checkArmRespB 67108864 .fixed (hmArm11 S) = true ∧
    checkArmRespB 67108864 (.bytes (Lin10.wireW 1)) (hmArm12 S) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

private theorem hmArm5_raw_respMax_ok (S : Setup) (F : AuthKindFuels) :
    checkArmRespB 67108864 qSendArgShp (hmArm5 S F) = true := by
  as_aux_lemma => kernel_rfl

private theorem hmArm6_raw_respMax_ok (S : Setup) (F : AuthKindFuels) :
    checkArmRespB 67108864 qSendArgShp (hmArm6 S F) = true := by
  as_aux_lemma => kernel_rfl

private theorem hmArm7_raw_respMax_ok (S : Setup) (F : AuthKindFuels) :
    checkArmRespB 67108864 qRecvArgShp (hmArm7 S F) = true := by
  as_aux_lemma => kernel_rfl

private theorem hmArm8_raw_respMax_ok (S : Setup) (F : AuthKindFuels) :
    checkArmRespB 67108864 qRecvArgShp (hmArm8 S F) = true := by
  as_aux_lemma => kernel_rfl

theorem hmArms_respMax_ok (S : Setup) (F : AuthKindFuels) :
    checkArmRespB 67108864 nat32Shp (canonPrfHmacC tightWidths (hmArm1 S F)) = true ∧
    checkArmRespB 67108864 nat32Shp (canonPrfHmacC tightWidths (hmArm2 S F)) = true ∧
    checkArmRespB 67108864 (.prod nat32Shp nat32Shp) (canonPrfHmacC tightWidths (hmArm3 S F)) = true ∧
    checkArmRespB 67108864 (.prod nat32Shp (.prod nat32Shp nat32Shp))
      (canonPrfHmacC tightWidths (hmArm4 S F)) = true ∧
    checkArmRespB 67108864 qSendArgShp (canonPrfHmacC tightWidths (hmArm5 S F)) = true ∧
    checkArmRespB 67108864 qSendArgShp (canonPrfHmacC tightWidths (hmArm6 S F)) = true ∧
    checkArmRespB 67108864 qRecvArgShp (canonPrfHmacC tightWidths (hmArm7 S F)) = true ∧
    checkArmRespB 67108864 qRecvArgShp (canonPrfHmacC tightWidths (hmArm8 S F)) = true ∧
    checkArmRespB 3000 (.bytes (Lin10.wireW 1)) (canonPrfHmacC tightWidths (hmArm9 S F)) = true ∧
    checkArmRespB 3000 (.prod (.bytes (Lin10.wireW 1)) (.bytes (Lin10.wireW 1)))
      (canonPrfHmacC tightWidths (hmArm10 S F)) = true ∧
    checkArmRespB 67108864 .fixed (canonPrfHmacC tightWidths (hmArm11 S)) = true ∧
    checkArmRespB 67108864 (.bytes (Lin10.wireW 1)) (canonPrfHmacC tightWidths (hmArm12 S)) = true := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ := hmArms_queriesInTightB S F
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := hmArms_raw_worst_ok S F
  obtain ⟨p1, p2, p3, p4, p9, p10, p11, p12⟩ := hmArms_light_raw_respMax_ok S F
  exact ⟨checkArmRespB_canon q1 r1 p1, checkArmRespB_canon q2 r2 p2,
    checkArmRespB_canon q3 r3 p3, checkArmRespB_canon q4 r4 p4,
    checkArmRespB_canon q5 r5 (hmArm5_raw_respMax_ok S F),
    checkArmRespB_canon q6 r6 (hmArm6_raw_respMax_ok S F),
    checkArmRespB_canon q7 r7 (hmArm7_raw_respMax_ok S F),
    checkArmRespB_canon q8 r8 (hmArm8_raw_respMax_ok S F),
    checkArmRespB_canon q9 r9 p9, checkArmRespB_canon q10 r10 p10,
    checkArmRespB_canon q11 r11 p11, checkArmRespB_canon q12 r12 p12⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntRespMax
