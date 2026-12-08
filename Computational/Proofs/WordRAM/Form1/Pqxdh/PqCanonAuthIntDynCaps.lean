/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes

/-!
# Answer-Guard Bridges & `noLoopsE` Helpers for `Auth.int` (`PqCanonAuthIntDynCaps`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynCaps

open OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Expr Ops Sig Ty pqAtomicSig)
open _root_.SignalPqxdh (Bytes QueryBudget)
open _root_.SignalPqxdh.Costed (pqPrfHmacIface)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_nat_len_le)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (prfHmac_hPA)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (EvalParams Lin10 VShp
  VShpOK checkQueryArgShp evalQueryAnsShp isFixedSortB layAnsShp wfShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound (checkQueryArgShp_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (auHmShortAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPrfHmacCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (pqChalAnsBudget)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqPrfHmacAnsBridge sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length pb_aEnc)

/-! ## §1. Answer-Guard Bridges (`auHmAns` → `.worst`, `auHmShortAns` → `.short`) -/

@[expose] def hmWorstAns : AnsPred pqPrfHmacIface :=
  nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap)

private def layAnsFixedOK : {t : Ty pqAtomicSig} → Lay t → Bool
  | _, .unit | _, .bool => true
  | _, .base b _ =>
      match b with
      | .pbytes _ => true
      | .bytes _ => false
      | _ => isFixedSortB b
  | _, .opt L => layAnsFixedOK L
  | _, .prod L M | _, .sum L M => layAnsFixedOK L && layAnsFixedOK M
  | _, _ => false

private theorem layAnsFixedOK_codLay (g : pqPrfHmacIface.Tag) :
    layAnsFixedOK (pqPrfHmacAnsBridge.codLay g) = true := by
  rcases g with (t0 | fm) | m
  · cases t0 <;> rfl
  · cases fm <;> rfl
  · rfl

private theorem layEnc_pbytes_len {m : ℕ+}
    (fr : Computational.Proofs.WordRAM.Native.Layout.Frame)
    (v : (Ty.base (S := pqAtomicSig) (.pbytes m)).denote) {cap : ℕ}
    (hlen : (layEnc sEnc (Lay.base (S := pqAtomicSig) (.pbytes m) fr) v).length ≤ cap) :
    (v : Bytes).length ≤ cap / 9 := by
  rw [sEnc_eq_aEnc] at hlen
  simp only [layEnc, pb_aEnc, bytes_encode_length] at hlen
  omega

private theorem wfShp_layAnsShp (B_ans : Lin10) :
    ∀ {t : Ty pqAtomicSig} (L : Lay t), layAnsFixedOK L = true → wfShp t (layAnsShp B_ans L) = true
  | _, .unit, _ => rfl
  | _, .bool, _ => rfl
  | _, .base b _, h => by
    cases b with
    | pbytes _ => rfl
    | bytes _ => exact Bool.noConfusion h
    | _ => exact h
  | _, .opt L, h => wfShp_layAnsShp B_ans L h
  | _, .prod L M, h => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    dsimp only [layAnsShp, wfShp]
    rw [wfShp_layAnsShp B_ans L h1, wfShp_layAnsShp B_ans M h2]
    rfl
  | _, .sum L M, h => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    dsimp only [layAnsShp, wfShp]
    rw [wfShp_layAnsShp B_ans L h1, wfShp_layAnsShp B_ans M h2]
    rfl
  | _, .nat, h | _, .natFix _, h | _, .list _, h | _, .tag _, h => Bool.noConfusion h

private theorem layAnsShp_vshpOK (P' : EvalParams) {cap : ℕ} :
    ∀ {t : Ty pqAtomicSig} (L : Lay t), layAnsFixedOK L = true → ∀ (v : t.denote),
      (layEnc sEnc L v).length ≤ cap →
      VShpOK P' t v (layAnsShp (Lin10.const (cap / 9)) L)
  | _, .unit, _, _, _ => trivial
  | _, .bool, _, _, _ => trivial
  | _, .base b fr, h, v, hlen => by
    cases b with
    | pbytes m =>
      have hb := layEnc_pbytes_len fr v hlen
      dsimp only [layAnsShp, VShpOK, Lin10.eval, Lin10.const]
      omega
    | bytes _ => exact Bool.noConfusion h
    | pu32 | u8 | u32 | u64 | bv128 | bv256 | bv512 | pk | idKey | plain | fin _ | pt
    | ghostSt | binSt =>
      exact h
  | _, .opt L, h, none, _ => ⟨wfShp_layAnsShp _ L h, trivial⟩
  | _, .opt L, h, some a, hlen =>
    ⟨wfShp_layAnsShp _ L h,
     layAnsShp_vshpOK P' L h a (by simp only [layEnc, List.length_cons] at hlen; omega)⟩
  | _, .prod L M, h, v, hlen => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨layAnsShp_vshpOK P' L h1 v.1 (by simp only [layEnc, List.length_append] at hlen; omega),
      layAnsShp_vshpOK P' M h2 v.2 (by simp only [layEnc, List.length_append] at hlen; omega)⟩
  | _, .sum L M, h, .inl a, hlen => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨wfShp_layAnsShp _ L h1, wfShp_layAnsShp _ M h2,
      layAnsShp_vshpOK P' L h1 a (by simp only [layEnc, List.length_cons] at hlen; omega)⟩
  | _, .sum L M, h, .inr b, hlen => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨wfShp_layAnsShp _ L h1, wfShp_layAnsShp _ M h2,
      layAnsShp_vshpOK P' M h2 b (by simp only [layEnc, List.length_cons] at hlen; omega)⟩
  | _, .nat, h, _, _ | _, .natFix _, h, _, _ | _, .list _, h, _, _ | _, .tag _, h, _, _ =>
    Bool.noConfusion h

theorem hmWorstAns_vshpOK {B_mk B_dom B_ad B_arg : Lin10}
    (P' : EvalParams) (_hW : P'.w1 + P'.w2 + P'.w3 + P'.w4 ≤ P'.W0)
    (g : pqPrfHmacIface.Tag) (sa : VShp) (x : (pqPrfHmacIface.dom g).denote)
    (y : (pqPrfHmacIface.cod g).denote)
    (_hwf : wfShp (pqPrfHmacIface.dom g) sa = true)
    (_hx : VShpOK P' (pqPrfHmacIface.dom g) x sa)
    (_hchk : checkQueryArgShp B_mk B_dom B_ad B_arg g sa = true)
    (hy : hmWorstAns g x y) :
    VShpOK P' (pqPrfHmacIface.cod g) y (evalQueryAnsShp .worst g sa) := by
  have hno := layAnsFixedOK_codLay g
  rcases g with (t0 | fm) | m
  · cases t0 with
    | kemKeyGen | kemEncaps =>
      have hlen : (layEnc sEnc (pqPrfHmacAnsBridge.codLay _) y).length ≤ 262144 := by
        simpa [hmWorstAns, nativeAnsAG, auPrfHmacCapG,
          Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPTagCapG] using hy
      have hv := layAnsShp_vshpOK P' (pqPrfHmacAnsBridge.codLay _) hno y hlen
      dsimp only [evalQueryAnsShp]; exact hv
    | isCanonical | sigVerify _ =>
      dsimp only [evalQueryAnsShp, pqPrfHmacAnsBridge,
        Computational.Proofs.WordRAM.Native.PqAnsBridge.pqPrfHmacCodLay, layAnsShp, VShpOK]
      trivial
    | x25519 | x25519Base | pow8 | sigPkGen | sigSign _
    | kemDecaps | hkdfDerive96 _ =>
      have hlen : (layEnc sEnc (pqPrfHmacAnsBridge.codLay _) y).length ≤ 131072 := by
        simpa [hmWorstAns, nativeAnsAG, auPrfHmacCapG,
          Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPTagCapG] using hy
      have hv := layAnsShp_vshpOK P' (pqPrfHmacAnsBridge.codLay _) hno y hlen
      dsimp only [evalQueryAnsShp]; exact hv
  · cases fm with
    | spqrInitSend p c | spqrInitRecv p c | aeadEnc p c m | aeadDec p c m =>
      have hlen : (layEnc sEnc (pqPrfHmacAnsBridge.codLay _) y).length ≤ 8388608 := by
        simpa [hmWorstAns, nativeAnsAG, auPrfHmacCapG,
          Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPTagCapG, authAnsCap] using hy
      have hv := layAnsShp_vshpOK P' (pqPrfHmacAnsBridge.codLay _) hno y hlen
      dsimp only [evalQueryAnsShp]; exact hv
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ =>
      have hlen : (layEnc sEnc (pqPrfHmacAnsBridge.codLay _) y).length ≤ 131072 := by
        simpa [hmWorstAns, nativeAnsAG, auPrfHmacCapG,
          Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPTagCapG] using hy
      have hv := layAnsShp_vshpOK P' (pqPrfHmacAnsBridge.codLay _) hno y hlen
      dsimp only [evalQueryAnsShp]; exact hv
  · have hlen : (layEnc sEnc (pqPrfHmacAnsBridge.codLay (.inr m)) y).length ≤ 131072 := by
      simpa [hmWorstAns, nativeAnsAG, auPrfHmacCapG] using hy
    have hv := layAnsShp_vshpOK P' (pqPrfHmacAnsBridge.codLay (.inr m)) hno y hlen
    dsimp only [evalQueryAnsShp]; exact hv

private theorem enc_nat_14_le : (BitCodec.encode (14 : Nat)).length ≤ 12 := by
  have h1 := encode_nat_len_le 14
  have h2 : Nat.log 2 (14 + 1) < 5 := Nat.log_lt_of_lt_pow (by positivity) (by decide)
  omega

set_option linter.style.haveILetI false in
theorem hmShortAns_vshpOK (w : ℕ) (hw0 : 0 < w)
    {B_mk B_dom B_ad B_arg : Lin10}
    (P' : EvalParams) (hW : P'.w1 + P'.w2 + P'.w3 + P'.w4 ≤ P'.W0)
    (g : pqPrfHmacIface.Tag) (sa : VShp) (x : (pqPrfHmacIface.dom g).denote)
    (y : (pqPrfHmacIface.cod g).denote)
    (hwf : wfShp (pqPrfHmacIface.dom g) sa = true)
    (hx : VShpOK P' (pqPrfHmacIface.dom g) x sa)
    (hchk : checkQueryArgShp B_mk B_dom B_ad B_arg g sa = true)
    (hy : (auHmShortAns w hw0 : AnsPred pqPrfHmacIface) g x y) :
    VShpOK P' (pqPrfHmacIface.cod g) y (evalQueryAnsShp .short g sa) := by
  have hno := layAnsFixedOK_codLay g
  rcases g with (t0 | fm) | m
  · cases t0 with
    | kemKeyGen =>
      have hlen : (layEnc sEnc (pqPrfHmacAnsBridge.codLay (.inl (.inl .kemKeyGen))) y).length
          ≤ 131072 :=
        prfHmac_hPA tightWidths (pqBaseSampFn w hw0) (.inl (.inl .kemKeyGen)) x y le_rfl hy.1
      have hv := layAnsShp_vshpOK P' (pqPrfHmacAnsBridge.codLay (.inl (.inl .kemKeyGen))) hno y hlen
      dsimp only [evalQueryAnsShp]; exact hv
    | kemEncaps =>
      have hlen : (layEnc sEnc (pqPrfHmacAnsBridge.codLay (.inl (.inl .kemEncaps))) y).length
          ≤ 131072 :=
        prfHmac_hPA tightWidths (pqBaseSampFn w hw0) (.inl (.inl .kemEncaps)) x y le_rfl hy.1
      have hv := layAnsShp_vshpOK P' (pqPrfHmacAnsBridge.codLay (.inl (.inl .kemEncaps))) hno y hlen
      dsimp only [evalQueryAnsShp]; exact hv
    | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | sigSign _ | sigVerify _
    | kemDecaps | hkdfDerive96 _ =>
      exact hmWorstAns_vshpOK P' hW (.inl (.inl _)) sa x y hwf hx hchk hy.2
  · cases fm with
    | spqrInitSend p c =>
      have hq := checkQueryArgShp_sound hW B_mk B_dom B_ad B_arg
        (.inl (.inr (.spqrInitSend p c))) sa x hchk hx
      rcases x with ⟨k, r⟩
      obtain ⟨hk, hr⟩ := hq
      have hCap : pqChalAnsBudget (pqPrfHmacAnsBridge.toQ (.inl (.inr (.spqrInitSend p c))) (k, r))
          ≤ 263700 := by
        have h14 := enc_nat_14_le
        change 2 * (BitCodec.encode (14 : Nat) ++ BitCodec.encode (k : Bytes) ++
            BitCodec.encode (r : Bytes)).length + 2 ^ 18 ≤ 263700
        simp only [List.length_append]
        rw [encode_bytes_len (k : Bytes), encode_bytes_len (r : Bytes)]
        change (k : Bytes).length ≤ 32 at hk
        change (r : Bytes).length ≤ 32 at hr
        omega
      have hlen : (layEnc sEnc (pqPrfHmacAnsBridge.codLay (.inl (.inr (.spqrInitSend p c)))) y).length
          ≤ 263700 :=
        prfHmac_hPA tightWidths (pqBaseSampFn w hw0)
          (.inl (.inr (.spqrInitSend p c))) (k, r) y hCap hy.1
      have hv := layAnsShp_vshpOK P' (pqPrfHmacAnsBridge.codLay _) hno y hlen
      dsimp only [evalQueryAnsShp]; exact hv
    | spqrInitRecv p c | aeadEnc p c m | aeadDec p c m
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ =>
      exact hmWorstAns_vshpOK P' hW (.inl (.inr _)) sa x y hwf hx hchk hy.2
  · exact hmWorstAns_vshpOK P' hW (.inr m) sa x y hwf hx hchk hy.2

/-! ## §2. Structural `compCapsOK` Certificates -/

@[expose] def hmKmax (b : QueryBudget) : Nat :=
  max 400 (3 * b.q_total + 1)

@[expose] def noLoopsE {S : Sig} {O : Ops S} :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a | _, _, .len a
  | _, _, .tconst a => noLoopsE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
      noLoopsE a && noLoopsE b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      noLoopsE c && noLoopsE a && noLoopsE b
  | _, _, .appendL _ _ _ | _, _, .findB _ _ _ | _, _, .anyB _ _ _ | _, _, .mapB _ _ _
  | _, _, .foldrB _ _ _ _ => false


end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynCaps
