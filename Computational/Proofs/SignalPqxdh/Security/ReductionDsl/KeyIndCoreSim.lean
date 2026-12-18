/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndCore -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic

/-!
# Simulation Lemmas for `KeyIndCore`

Connects evaluation of the `ReductionDsl` branches in `KeyIndCore` to the reference `OracleComp`
handler `pqxdhKeyIndImplPrim` when all game-state lists lie within the loop bound `K`.
-/

public section

set_option autoImplicit false

open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.FgGapDh
open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh.LegacyCosted
open OracleSpec OracleComp

namespace SignalPqxdh.Security.ReductionDsl.KeyInd

@[simp] theorem Ext.step_wk' {Γ Δ : List PT} {σ τ : PT} [h : Ext Γ Δ] (x : Var Γ τ) :
    (Ext.step (σ := σ)).wk x = .succ (h.wk x) := rfl
@[simp] theorem Ext.refl_wk' {Γ : List PT} {τ : PT} (x : Var Γ τ) : (Ext.refl).wk x = x := rfl
@[simp] theorem Env.get_zero' {Γ : List PT} {τ : PT} (x : τ.denote) (env : Env Γ) :
    (Env.cons x env).get Var.zero = x := rfl
@[simp] theorem Env.get_succ' {Γ : List PT} {τ σ : PT} (i : Var Γ τ) (x : σ.denote) (env : Env Γ) :
    (Env.cons x env).get (Var.succ i) = env.get i := rfl

@[simp] theorem litB_eval (w : ℕ+) (bs : Bytes) {Γ : List PT} (env : Env Γ) : (litB w bs).eval env = bs := rfl
@[simp] theorem catB_eval {m n : ℕ+} {Γ : List PT} (a : Expr pqxdhOps Γ (B m)) (b : Expr pqxdhOps Γ (B n))
    (env : Env Γ) :
    (catB a b).eval env = a.eval env ++ b.eval env := rfl
@[simp] theorem consB_eval {w : ℕ+} {Γ : List PT} (b : UInt8) (a : Expr pqxdhOps Γ (B w)) (env : Env Γ) :
    (consB b a).eval env = b :: a.eval env := rfl
@[simp] theorem widenB_eval (w d : ℕ+) {Γ : List PT} (a : Expr pqxdhOps Γ (B w)) (env : Env Γ) :
    (widenB w d a).eval env = a.eval env := rfl
@[simp] theorem takeKB_eval (w k : ℕ+) {Γ : List PT} (a : Expr pqxdhOps Γ (B w)) (env : Env Γ) :
    (takeKB w k a).eval env = (a.eval env).take k := rfl
@[simp] theorem dropB_eval {w : ℕ+} {Γ : List PT} (n : Expr pqxdhOps Γ .nat) (a : Expr pqxdhOps Γ (B w))
    (env : Env Γ) :
    (dropB n a).eval env = (a.eval env).drop (n.eval env) := rfl
@[simp] theorem lenB_eval {w : ℕ+} {Γ : List PT} (a : Expr pqxdhOps Γ (B w)) (env : Env Γ) :
    (lenB a).eval env = (a.eval env).length := rfl
@[simp] theorem eqB_eval {m n : ℕ+} {Γ : List PT} (a : Expr pqxdhOps Γ (B m)) (b : Expr pqxdhOps Γ (B n))
    (env : Env Γ) :
    (eqB a b).eval env = (a.eval env == b.eval env) := rfl
@[simp] theorem u32OfNat_eval {Γ : List PT} (n : Expr pqxdhOps Γ .nat) (env : Env Γ) :
    (u32OfNat n).eval env = UInt32.ofNat (n.eval env) := rfl
@[simp] theorem eqU32_eval {Γ : List PT} (a b : Expr pqxdhOps Γ U32) (env : Env Γ) :
    (eqU32 a b).eval env = (a.eval env == b.eval env) := rfl
@[simp] theorem letV_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {τ₁ τ₂ : PT} (e : Expr pqxdhOps Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂) (env : Env Γ) :
    (letV e k).eval env = (k .zero).eval (.cons (e.eval env) env) := by simp [letV, Comp.eval]
@[simp] theorem orE_eval {Γ : List PT} (a b : Expr pqxdhOps Γ .bool) (env : Env Γ) :
    (orE a b).eval env = (a.eval env || b.eval env) := by
  simp only [orE, Expr.eval]
  cases a.eval env <;> rfl
@[simp] theorem mulRight_eval {Γ : List PT} (a : Expr pqxdhOps Γ .nat) (k : ℕ) (env : Env Γ) :
    (mulRight a k).eval env = a.eval env * k := by simp only [mulRight, Expr.eval, Nat.mul_comm]
@[simp] theorem natEq_eval {Γ : List PT} (a b : Expr pqxdhOps Γ .nat) (env : Env Γ) :
    (natEq a b).eval env = (a.eval env == b.eval env) := by
  simp only [natEq, Expr.eval]
  cases h : a.eval env == b.eval env <;> simp_all
@[simp] theorem sBool_eval {Γ : List PT} (env : Env Γ) :
    (sBool).eval env = SignalPqxdh.Security.embedUnif ($ᵗ Bool) :=
  rfl
@[simp] theorem sBytes32_eval {Γ : List PT} (env : Env Γ) :
    (sBytes32).eval env = SignalPqxdh.Security.embedUnif sampleBytes32 :=
  rfl
@[simp] theorem sRandom64_eval {Γ : List PT} (env : Env Γ) :
    (sRandom64).eval env = SignalPqxdh.Security.embedUnif sampleRandom64 :=
  rfl
@[simp] theorem sDrKey96_eval {Γ : List PT} (env : Env Γ) :
    (sDrKey96).eval env = drKeyToVal <$> SignalPqxdh.Security.embedUnif sampleDRKey96 := by
  simp only [sDrKey96, Comp.eval, Iface.liftP, pqPrimIface, pqSamplers, PSamp.run, simulateQ_map]
  rfl
@[simp] theorem sIndex_eval (N : ℕ) {Γ : List PT} (env : Env Γ) :
    (sIndex N).eval env = SignalPqxdh.Security.embedUnif (sampleIndexRange N) := rfl

local macro "kcs_q" q:Lean.Parser.Tactic.simpLemma : tactic =>
  `(tactic| simp [$q, Comp.eval, pqPrimIface, SignalPqxdh.LegacyCosted.PTag.enc, SignalPqxdh.LegacyCosted.PTag.dec,
    primQ])

@[simp] theorem qX25519_eval {Γ : List PT} (e : Expr pqxdhOps Γ (.prod (B 32) (B 32))) (env : Env Γ) :
    (qX25519 e).eval env = primQ (.x25519 (e.eval env).1 (e.eval env).2) := by kcs_q qX25519
@[simp] theorem qX25519Base_eval {Γ : List PT} (e : Expr pqxdhOps Γ (B 32)) (env : Env Γ) :
    (qX25519Base e).eval env = primQ (.x25519Base (e.eval env)) := by kcs_q qX25519Base
@[simp] theorem qIsCanonical_eval {Γ : List PT} (e : Expr pqxdhOps Γ (B 32)) (env : Env Γ) :
    (qIsCanonical e).eval env = primQ (.isCanonical (e.eval env)) := by kcs_q qIsCanonical
@[simp] theorem qPow8_eval {Γ : List PT} (e : Expr pqxdhOps Γ (B 32)) (env : Env Γ) :
    (qPow8 e).eval env = primQ (.pow8 (e.eval env)) := by kcs_q qPow8
@[simp] theorem qSigPkGen_eval {Γ : List PT} (e : Expr pqxdhOps Γ (B 32)) (env : Env Γ) :
    (qSigPkGen e).eval env = primQ (.sigPkGen (e.eval env)) := by kcs_q qSigPkGen
@[simp] theorem qSigSign_eval (m : ℕ+) {Γ : List PT} (e : Expr pqxdhOps Γ (.prod (B 32) (.prod (B m) (B 64))))
    (env : Env Γ) :
    (qSigSign m e).eval env = primQ (.sigSign (e.eval env).1 (e.eval env).2.1 (e.eval env).2.2) := by
  kcs_q qSigSign
@[simp] theorem qSigVerify_eval (m : ℕ+) {Γ : List PT} (e : Expr pqxdhOps Γ (.prod (B 32) (.prod (B m) (B 64))))
    (env : Env Γ) :
    (qSigVerify m e).eval env = primQ (.sigVerify (e.eval env).1 (e.eval env).2.1 (e.eval env).2.2) := by
  kcs_q qSigVerify
@[simp] theorem qKemKeyGen_eval {Γ : List PT} (e : Expr pqxdhOps Γ (B 64)) (env : Env Γ) :
    (qKemKeyGen e).eval env = primQ (.kemKeyGen (e.eval env)) := by kcs_q qKemKeyGen
@[simp] theorem qKemEncaps_eval {Γ : List PT} (e : Expr pqxdhOps Γ (.prod (B 1568) (B 32))) (env : Env Γ) :
    (qKemEncaps e).eval env = primQ (.kemEncaps (e.eval env).1 (e.eval env).2) := by kcs_q qKemEncaps
@[simp] theorem qKemDecaps_eval {Γ : List PT} (e : Expr pqxdhOps Γ (.prod (B 3168) (B 1568))) (env : Env Γ) :
    (qKemDecaps e).eval env = primQ (.kemDecaps (e.eval env).1 (e.eval env).2) := by kcs_q qKemDecaps
@[simp] theorem qHkdfDerive96_eval (w : ℕ+) {Γ : List PT} (e : Expr pqxdhOps Γ (B w)) (env : Env Γ) :
    (qHkdfDerive96 w e).eval env = drKeyToVal <$> primQ (.hkdfDerive96 (e.eval env)) := by
  kcs_q qHkdfDerive96

@[simp] theorem findML_prim {α : Type} (p : α → OracleComp PrimBaseSpec Bool) (L : List α) :
    findML p L = findMPrim p L := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [findML, findMPrim, ih]
@[simp] theorem anyML_prim {α : Type} (p : α → OracleComp PrimBaseSpec Bool) (L : List α) :
    anyML p L = anyMPrim p L := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [anyML, anyMPrim, ih]
theorem findML_map {ι : Type} {T : OracleSpec ι} {α β : Type} (f : α → β) (p : β → OracleComp T Bool) (L : List α) :
    findML p (L.map f) = (Option.map f) <$> findML (fun x => p (f x)) L := by
  induction L with
  | nil => simp [findML]
  | cons _ _ ih =>
    simp only [List.map_cons, findML, ih, map_eq_bind_pure_comp, bind_assoc]
    congr 1
    funext b
    cases b <;> simp
theorem anyML_map {ι : Type} {T : OracleSpec ι} {α β : Type} (f : α → β) (p : β → OracleComp T Bool) (L : List α) :
    anyML p (L.map f) = anyML (fun x => p (f x)) L := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, anyML, ih]
theorem findMPrim_map {α β : Type} (f : α → β) (p : β → OracleComp PrimBaseSpec Bool) (L : List α) :
    findMPrim p (L.map f) = (Option.map f) <$> findMPrim (fun x => p (f x)) L := by
  simp only [← findML_prim, findML_map]
theorem anyMPrim_map {α β : Type} (f : α → β) (p : β → OracleComp PrimBaseSpec Bool) (L : List α) :
    anyMPrim p (L.map f) = anyMPrim (fun x => p (f x)) L := by simp only [← anyML_prim, anyML_map]

@[expose] def sidEqV : sessionIdTy.denote → sessionIdTy.denote → Bool
  | .inl a, .inl b => a.1 == b.1 && a.2 == b.2
  | .inr (.inl a), .inr (.inl b) => a.1 == b.1 && a.2 == b.2
  | .inr (.inr (.inl a)), .inr (.inr (.inl b)) => a.1 == b.1 && (a.2.1 == b.2.1 && a.2.2 == b.2.2)
  | .inr (.inr (.inr a)), .inr (.inr (.inr b)) => a.1 == b.1 && (a.2.1 == b.2.1 && a.2.2 == b.2.2)
  | _, _ => false

@[simp] theorem sidEq_eval {Γ : List PT} (a b : Expr pqxdhOps Γ sessionIdTy) (env : Env Γ) :
    (sidEq a b).eval env = sidEqV (a.eval env) (b.eval env) := by
  simp only [sidEq, eLet2, eLet, eCaseSum, v, nat2Eq, nat3Eq, natEq_eval, Expr.eval, Env.get, Ext.step_wk',
    Ext.refl_wk']
  generalize a.eval env = x
  generalize b.eval env = y
  rcases x with x | x | x | x <;> rcases y with y | y | y | y <;> rfl
@[simp] theorem sidEqV_enc {S : Setup} (x y : SessionId S) :
    sidEqV (sessionIdToVal x) (sessionIdToVal y) = (x == y) := by
  cases x <;> cases y <;> (rw [Bool.eq_iff_iff]; simp [sidEqV, sessionIdToVal, sidV, Fin.ext_iff])
@[simp] theorem encEC_eval {Γ : List PT} (pk : Expr pqxdhOps Γ (B 32)) (env : Env Γ) :
    (encEC pk).eval env = encodeEC (pk.eval env) :=
  rfl
@[simp] theorem encKEM_eval {Γ : List PT} (pk : Expr pqxdhOps Γ (B 1568)) (env : Env Γ) :
    (encKEM pk).eval env = encodeKEM (pk.eval env) :=
  rfl
@[simp] theorem buildSecretsE_eval {Γ : List PT} (d1 d2 d3 ss : Expr pqxdhOps Γ (B 32))
    (d4 : Expr pqxdhOps Γ (.opt (B 32))) (env : Env Γ) :
    (buildSecretsE d1 d2 d3 d4 ss).eval env =
      buildSecrets (d1.eval env) (d2.eval env) (d3.eval env) (d4.eval env) (ss.eval env) := by
  simp only [buildSecretsE, buildSecrets, eLet2, eLet, eCaseOpt, v, Expr.eval, Ext.step_wk', Ext.refl_wk',
    Env.get_zero', Env.get_succ']
  cases d4.eval env <;> rfl

syntax "core_simp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| core_simp [$xs,*]) =>
    `(tactic| simp only [Comp.eval, Expr.eval,
      litB_eval, catB_eval, consB_eval, widenB_eval, takeKB_eval,
      dropB_eval, lenB_eval, eqB_eval,
      u32OfNat_eval, eqU32_eval,
      Env.get, Ext.step_wk',
      Ext.refl_wk', keyIndStateToVal, natEq_eval, orE_eval, mulRight_eval, letV_eval,
      sBool_eval, sBytes32_eval, sRandom64_eval, sDrKey96_eval, sIndex_eval,
      qX25519_eval, qX25519Base_eval, qIsCanonical_eval, qPow8_eval, qSigPkGen_eval,
      qSigSign_eval, qSigVerify_eval, qKemKeyGen_eval, qKemEncaps_eval, qKemDecaps_eval,
      qHkdfDerive96_eval, findML_prim, anyML_prim,
      ↓reduceIte, ite_true, ite_false, List.any_map, List.find?_map, List.map_map,
      Function.comp_def, Env.get_zero', Env.get_succ', List.length_map,
      keyIndSessionEntryToVal, keyIndRespEntryToVal, sidEq_eval, sidEqV_enc,
      v, bindV, caseOptV, caseSumV, findMV, anyMV, mapMV, foldMV,
      eLet, eLet2, eCaseOpt, eCaseSum, eFind, eAny, eMap,
      nat2Eq, nat3Eq, optBytesEq, optU32Eq, kyberEq, nonZero32,
      buildSecretsE_eval, encEC_eval, encKEM_eval,
      stSecb, stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb, stRo, stAdv,
      stMk, stUpd, peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk, peCorrupted, peMk, peUpd,
      sbSpkSk, sbSpkPk, sbSpkSig, sbPqspkSk, sbPqspkPk, sbPqspkSig, sbRevealed, sbMk, sbUpd,
      oeOpkSk, oeOpkPk, oeConsumed, oeMk, oeUpd,
      seSid, seHonestPeer, sePeerIk, sePeerSpk, sePeerOpk, sePeerPqspk,
      seSpkHon, seOpkHon, sePqspkHon, seEkASk, seFresh, seDrReal, seDrRand,
      seHdr, seTested, seRevealed, seMk, seUpd,
      reSid, reRespIk, reSpk, reOpk, rePqspk, reHdr, reSenderHonest,
      reDrReal, reDrRand, reTested, reRevealed, reMk, reUpd,
      buIkB, buSpkId, buSpkB, buSpkSig, buOpkB, buPqspkId, buPqspkB, buPqspkSig, buMk,
      hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId, hdKemCt, hdMk,
      rNone, rInitPrin, rPk, rCorr, rBundle, rHdr, rInitUnfresh, rAccFresh, rDrKey, rDh, rSpkSk,
      isSomeE, getDBytes, optFst, optSnd, dhOptNZ, guardE, rs, kyberCheckE, freshE, emptyStE,
      aiIkSk, aiSpkSk, aiOpkSk, aiPqSk, aiReplay, aiHdr, qK, qJ, qO, qHdr, qKJO, initSidE, $xs,*])

structure KeyIndListsBounded {S : Setup} (st : KeyIndState S) (n : Nat) : Prop where
  principals_le       : st.principals.length ≤ n
  spkBundles_le       : st.spkBundles.length ≤ n
  opkEntries_le       : st.opkEntries.length ≤ n
  sessions_le         : st.sessions.length ≤ n
  respSessions_le     : st.respSessions.length ≤ n
  usedRecvOPK_le      : st.usedRecvOPK.length ≤ n
  usedRecvNoOPK_le    : st.usedRecvNoOPK.length ≤ n
  usedKyberTriples_le : st.seenKyberBaseKeys.length ≤ n
  roCache_le          : st.roCache.length ≤ n
  advKeys_le          : st.advKeys.length ≤ n

theorem nat3_beq (x : ℕ × ℕ × ℕ) (a b c : ℕ) : (x == (a, b, c)) = (x.1 == a && (x.2.1 == b && x.2.2 == c)) := by
  rcases x with ⟨_, _, _⟩
  rfl
theorem nat2_beq (x : ℕ × ℕ) (a b : ℕ) : (x == (a, b)) = (x.1 == a && x.2 == b) := by
  rcases x with ⟨_, _⟩
  rfl

@[expose] def encRS {S : Setup} (p : KeyIndResponse × KeyIndState S) : RS.denote :=
  (keyIndRespToVal p.1, keyIndStateToVal p.2)

@[expose] def decPrin (l : List (Nat × principalEntryTy.denote)) : List (Nat × PrincipalEntry) :=
  l.map (Prod.map id valToPrincipalEntry)
@[expose] def decSpks (l : List ((Nat × Nat) × spkBundleEntryTy.denote)) :
    List ((Nat × Nat) × SpkBundleEntry) := l.map (Prod.map id valToSpkBundleEntry)
@[expose] def decOpks (l : List ((Nat × Nat × Nat) × opkEntryTy.denote)) :
    List ((Nat × Nat × Nat) × OpkEntry) := l.map (Prod.map id valToOpkEntry)

@[simp] theorem decPrin_enc (l : List (Nat × PrincipalEntry)) :
    decPrin (l.map (Prod.map id principalEntryToVal)) = l := by
  simp [decPrin, List.map_map]
  exact List.map_id'' (fun _ => rfl) l
@[simp] theorem decSpks_enc (l : List ((Nat × Nat) × SpkBundleEntry)) :
    decSpks (l.map (Prod.map id spkBundleEntryToVal)) = l := by
  simp [decSpks, List.map_map]
  exact List.map_id'' (fun _ => rfl) l
@[simp] theorem decOpks_enc (l : List ((Nat × Nat × Nat) × OpkEntry)) :
    decOpks (l.map (Prod.map (fun (u, j, o) => (u, (j, o))) opkEntryToVal)) = l := by
  simp [decOpks, List.map_map]
  exact List.map_id'' (fun _ => rfl) l

theorem ite_unit_bind {α : Type} (c : Prop) [Decidable c] (f : Unit → Option α) :
    (if c then some () else none).bind f = if c then f () else none := by split <;> rfl
theorem ite_none_unit_bind {α : Type} (c : Prop) [Decidable c] (f : Unit → Option α) :
    (if c then none else some ()).bind f = if c then none else f () := by split <;> rfl

@[simp] theorem decOpks_enc' (l : List ((Nat × Nat × Nat) × OpkEntry)) :
    decOpks (l.map (Prod.map (fun x => (x.1, x.2.1, x.2.2)) opkEntryToVal)) = l := by
  simp [decOpks, List.map_map]
  exact List.map_id'' (fun _ => rfl) l

@[simp] theorem findMPrim_take_map {α β : Type} (f : α → β) (p : β → OracleComp PrimBaseSpec Bool) (n : Nat)
    (L : List α) :
    findMPrim p ((L.map f).take n) = Option.map f <$> findMPrim (fun x => p (f x)) (L.take n) := by
  rw [← List.map_take, findMPrim_map]

section Helpers
variable (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ] (st : Var Γ keyIndStateTy) (env : Env Δ)

theorem take_minK {α : Type} (K N : Nat) (l : List α) : l.take (min K N) = (l.take K).take N := by
  rw [List.take_take, Nat.min_comm]
theorem bind_congr2 {m : Type → Type} [Monad m] {α β : Type} {a b : m α} {f g : α → m β} (h : a = b)
    (h' : ∀ x, f x = g x) :
    a >>= f = b >>= g := by
  subst h
  exact congrArg _ (funext h')

@[simp] theorem findHonestC_eval (ik : Expr pqxdhOps Δ (B 32)) :
    (findHonestC S K st ik).eval env =
      Option.map (Prod.map id principalEntryToVal) <$> findHonestPrincipalPrim S
    ((decPrin (env.get (Ext.wk st)).2.1).take K) (ik.eval env) := by
  unfold findHonestC findHonestPrincipalPrim
  core_simp []
  generalize (env.get (Ext.wk st)).2.1 = l
  have hl : l = (decPrin l).map (Prod.map id principalEntryToVal) := by
    simp only [decPrin, List.map_map]
    exact (List.map_id'' (fun _ => rfl) l).symm
  (conv_lhs => rw [hl])
  rw [take_minK, ← List.map_take, ← List.map_take, findMPrim_map]
  simp only [Prod.map_snd, principalEntryToVal]

theorem decSpks_rt (l : (Ty.list (.prod (.prod .nat .nat) spkBundleEntryTy)).denote) :
    l = (decSpks l).map (Prod.map id spkBundleEntryToVal) := by
  simp only [decSpks, List.map_map]
  exact (List.map_id'' (fun _ => rfl) l).symm
theorem decOpks_rt (l : (Ty.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy)).denote) :
    l = (decOpks l).map (Prod.map id opkEntryToVal) := by
  simp only [decOpks, List.map_map]
  exact (List.map_id'' (fun _ => rfl) l).symm

@[simp] theorem isAdvRegC_eval (pk : Expr pqxdhOps Δ (B 32)) :
    (isAdvRegC K st pk).eval env = isAdvRegisteredPrim ((env.get (Ext.wk st)).2.2.2.2.2.2.2.2.2.2.take K)
    (pk.eval env) := by
  unfold isAdvRegC isAdvRegisteredPrim
  core_simp []

@[simp] theorem isGameSpkC_eval (pk : Expr pqxdhOps Δ (B 32)) :
    (isGameSpkC S K st pk).eval env = isGameSpkPrim S ((decSpks (env.get (Ext.wk st)).2.2.1).take K)
    (pk.eval env) := by
  unfold isGameSpkC isGameSpkPrim
  core_simp []
  generalize (env.get (Ext.wk st)).2.2.1 = l
  (conv_lhs => rw [decSpks_rt l])
  rw [take_minK, ← List.map_take, ← List.map_take, anyMPrim_map]
  simp only [Prod.map_snd, spkBundleEntryToVal]

@[simp] theorem isGameOpkC_eval (pk : Expr pqxdhOps Δ (B 32)) :
    (isGameOpkC S K st pk).eval env = isGameOpkPrim S ((decOpks (env.get (Ext.wk st)).2.2.2.1).take K)
    (pk.eval env) := by
  unfold isGameOpkC isGameOpkPrim
  core_simp []
  generalize (env.get (Ext.wk st)).2.2.2.1 = l
  (conv_lhs => rw [decOpks_rt l])
  rw [take_minK, ← List.map_take, ← List.map_take, anyMPrim_map]
  simp only [Prod.map_snd, opkEntryToVal]

@[simp] theorem resolveSigPkC_eval (ik : Expr pqxdhOps Δ (B 32)) :
    (resolveSigPkC S K st ik).eval env = resolveSigPkPrim S ((decPrin (env.get (Ext.wk st)).2.1).take K)
    (ik.eval env) := by
  unfold resolveSigPkC resolveSigPkPrim
  simp only [letV_eval, bindV, Comp.eval, findHonestC_eval]
  core_simp [map_eq_bind_pure_comp, bind_assoc, pure_bind]
  congr 1
  funext o
  cases o <;> rfl

@[simp] theorem honestPeerC_eval (ik : Expr pqxdhOps Δ (B 32)) :
    (honestPeerC S K st ik).eval env = isHonestUncorruptedPeerPrim S ((decPrin (env.get (Ext.wk st)).2.1).take K)
    (ik.eval env) := by
  unfold honestPeerC isHonestUncorruptedPeerPrim
  simp only [bindV, Comp.eval, findHonestC_eval]
  core_simp [map_eq_bind_pure_comp, bind_assoc, pure_bind]
  congr 1
  funext o
  rcases o with _ | ⟨_, e⟩
  · rfl
  · cases e.corrupted <;> rfl

@[simp] theorem koskSenderOkC_eval (ik : Expr pqxdhOps Δ (B 32)) :
    (koskSenderOkC S K st ik).eval env =
      koskSenderOkPrim S ((decPrin (env.get (Ext.wk st)).2.1).take K)
    ((env.get (Ext.wk st)).2.2.2.2.2.2.2.2.2.2.take K) (ik.eval env) := by
  unfold koskSenderOkC koskSenderOkPrim isGameIdKeyPrim
  simp only [letV_eval, bindV, Comp.eval, findHonestC_eval, isAdvRegC_eval]
  core_simp [map_eq_bind_pure_comp, bind_assoc, pure_bind]
  congr 1
  funext o
  congr 1
  funext _
  cases o <;> rfl

@[simp] theorem koskBundleOkC_eval {Γ₂ : List PT} [Ext Γ₂ Δ] (bu : Var Γ₂ preKeyBundleTy) :
    (koskBundleOkC S K st bu).eval env =
      koskBundleOkPrim S ((decPrin (env.get (Ext.wk st)).2.1).take K) ((decSpks (env.get (Ext.wk st)).2.2.1).take K)
        ((decOpks (env.get (Ext.wk st)).2.2.2.1).take K) ((env.get (Ext.wk st)).2.2.2.2.2.2.2.2.2.2.take K)
        (valToPreKeyBundle (env.get (Ext.wk bu))) := by
  unfold koskBundleOkC koskBundleOkPrim isGameIdKeyPrim
  simp only [bindV, caseOptV, Comp.eval, findHonestC_eval, isAdvRegC_eval, isGameSpkC_eval, isGameOpkC_eval]
  core_simp [map_eq_bind_pure_comp, bind_assoc, pure_bind]
  simp only [valToPreKeyBundle, bundleOfV]
  congr 1
  funext x
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext _
  rcases (env.get (Ext.wk bu)).2.2.2.2.1 with _ | ⟨_, _⟩ <;> cases x <;> rfl

@[expose] def decRo (l : List (Bytes × drKeyTy.denote)) : List (Bytes × DRKey) :=
  l.map (Prod.map id valToDrKey)
@[simp] theorem decRo_enc (l : List (Bytes × DRKey)) : decRo (l.map (Prod.map id drKeyToVal)) = l := by
  simp [decRo, List.map_map]
  exact List.map_id'' (fun _ => rfl) l
theorem decRo_rt (l : (Ty.list (.prod (B 192) drKeyTy)).denote) : l = (decRo l).map (Prod.map id drKeyToVal) := by
  simp only [decRo, drKeyToVal, valToDrKey, List.map_map]
  exact (List.map_id'' (fun _ => rfl) l).symm

@[expose] def evalHkdfOrRoK (K : Nat) (useRo : Bool) (roCache : List (Bytes × DRKey)) (secrets : Bytes) :
    OracleComp PrimBaseSpec (DRKey × List (Bytes × DRKey)) := do
  if !useRo then
    let dk ← primQ (.hkdfDerive96 secrets)
    return (dk, roCache)
  else
    match (roCache.take K).find? (fun (inp, _) => inp == secrets) with
    | some (_, dk) => return (dk, roCache)
    | none =>
      let dk ← embedUnif sampleDRKey96
      return (dk, (secrets, dk) :: roCache)

@[simp] theorem evalHkdfOrRoK_eq (K : Nat) (useRo : Bool) (roCache : List (Bytes × DRKey)) (secrets : Bytes)
    (h : roCache.length ≤ K) :
    evalHkdfOrRoK K useRo roCache secrets = evalHkdfOrRoPrim useRo roCache secrets := by
  unfold evalHkdfOrRoK evalHkdfOrRoPrim
  rw [List.take_of_length_le h]
  cases useRo
  · rfl
  · rcases hf : roCache.find? (fun x => x.1 == secrets) with _ | ⟨_, _⟩ <;> simp [hf]

@[simp] theorem hkdfOrRoC_eval (useRo : Bool) (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfOrRoC K useRo st sec).eval env =
      (fun p => (drKeyToVal p.1, p.2.map (Prod.map id drKeyToVal))) <$>
        evalHkdfOrRoK K useRo (decRo (env.get (Ext.wk st)).2.2.2.2.2.2.2.2.2.1) (sec.eval env) := by
  unfold hkdfOrRoC evalHkdfOrRoK
  cases useRo
  · core_simp [Bool.false_eq_true]
    generalize (env.get (Ext.wk st)).2.2.2.2.2.2.2.2.2.1 = l
    (conv_lhs => rw [decRo_rt l])
    simp [drKeyV, drKeyToVal]
  · core_simp []
    generalize (env.get (Ext.wk st)).2.2.2.2.2.2.2.2.2.1 = l
    conv_lhs => rw [decRo_rt l]
    simp only [← List.map_take, List.find?_map, Function.comp_def]
    rcases hf : (List.take K (decRo l)).find? (fun x => x.1 == sec.eval env) with _ | ⟨_, _⟩ <;> simp [hf]

@[expose] def acceptKeysV (ikSk spkSk : Bytes) (opkSk : Option Bytes) (pqSk : Bytes) (replay : Bool)
    (hdr : HandshakeHdr) : OracleComp PrimBaseSpec (Option DRKey) :=
  acceptKeysPrim ⟨ikSk, [], spkSk, [], opkSk, pqSk, [], true, replay, hdr⟩

@[simp] theorem acceptKeysPrim_eq (a b c d : Bytes) (e : Option Bytes) (f g : Bytes) (r : Bool) (h : HandshakeHdr) :
    acceptKeysPrim ⟨a, b, c, d, e, f, g, true, r, h⟩ = acceptKeysV a c e f r h := rfl

private theorem opt_map_ite {α β : Type} (f : α → β) (c : Prop) [Decidable c] (a b : Option α) :
    Option.map f (if c then a else b) = if c then Option.map f a else Option.map f b := by
  split_ifs <;> rfl

private theorem opt_guard_eq {α : Type} (p : Prop) [Decidable p] (m : Option α) :
    (guard p >>= fun _ => m) = if p then m else none := by
  by_cases hp : p <;> simp [guard, hp]

private theorem opt_map_ite' {α β : Type} (f : α → β) (p : Prop) [Decidable p] (m : Option α) :
    Option.map f (if p then m else none) = if p then Option.map f m else none := by
  by_cases hp : p <;> simp [hp]

private theorem acceptKeys_ite_tail (r canon : Bool) (h1 h2 dh1 dh2 dh3 : Bytes)
    (innerL : Option drKeyT.denote) (innerR : Option DRKey)
    (h : innerL = Option.map drKeyToVal innerR) :
    (if r = true then
      if (h1.length == 32) = true then
        if (h2.length == 32) = true then
          if canon = true then
            if (!(dh1 == List.replicate 32 0)) = true then
              if (!(dh2 == List.replicate 32 0)) = true then
                if (!(dh3 == List.replicate 32 0)) = true then innerL else none
              else none
            else none
          else none
        else none
      else none
    else none) =
    Option.map drKeyToVal (do
      guard True
      guard (r = true)
      guard ((h1.length == 32) = true)
      guard ((h2.length == 32) = true)
      guard (canon = true)
      guard ((dh1 != List.replicate 32 0) = true)
      guard ((dh2 != List.replicate 32 0) = true)
      guard ((dh3 != List.replicate 32 0) = true)
      innerR) := by
  simp only [opt_guard_eq, ↓reduceIte, opt_map_ite', bne]
  refine if_congr Iff.rfl ?_ rfl
  refine if_congr Iff.rfl ?_ rfl
  refine if_congr Iff.rfl ?_ rfl
  refine if_congr Iff.rfl ?_ rfl
  refine if_congr Iff.rfl ?_ rfl
  refine if_congr Iff.rfl ?_ rfl
  exact if_congr Iff.rfl h rfl

private theorem oc_bind_congr {α β : Type} {a : OracleComp PrimBaseSpec α}
    {f g : α → OracleComp PrimBaseSpec β} (h : ∀ x, f x = g x) :
    a >>= f = a >>= g :=
  congrArg (Bind.bind a) (funext h)

omit [Ext Γ Δ] in
@[simp] theorem acceptKeysC_eval (inp : Expr pqxdhOps Δ accInpTy) :
    (acceptKeysC inp).eval env =
      Option.map drKeyToVal <$> acceptKeysV (inp.eval env).1 (inp.eval env).2.1
        (inp.eval env).2.2.1 (inp.eval env).2.2.2.1 (inp.eval env).2.2.2.2.1
        (valToHandshakeHdr (inp.eval env).2.2.2.2.2) := by
  unfold acceptKeysC acceptKeysV acceptKeysPrim
  simp only [letV_eval, bindV, Comp.eval, qIsCanonical_eval, qX25519_eval, qKemDecaps_eval,
    qHkdfDerive96_eval, getDBytes, aiIkSk, aiSpkSk, aiOpkSk, aiPqSk, aiReplay,
    aiHdr, hdIkAPk, hdEkAPk, hdOpkId, hdKemCt, eCaseOpt, litB_eval, v, Expr.eval, Env.get_zero',
    Env.get_succ', Ext.step_wk', Ext.refl_wk', valToHandshakeHdr, hdrOfV, map_eq_bind_pure_comp,
    bind_assoc, pure_bind]
  generalize inp.eval env = i
  rcases i with ⟨ik, spk, o, pq, r, h1, h2, h3, h4, h5, h6⟩
  dsimp only
  refine oc_bind_congr fun canon => oc_bind_congr fun dh1 => oc_bind_congr fun dh2 => oc_bind_congr fun dh3 => ?_
  refine bind_congr2 (by cases o <;> rfl) fun dh4r => oc_bind_congr fun ss => ?_
  refine bind_congr2 (by
    congr 2; rw [buildSecretsE_eval]
    simp only [Expr.eval, Env.get_zero', Env.get_succ', litB_eval]
    cases h4 <;> cases o <;> cases ss <;> rfl) fun hk => ?_
  simp only [Function.comp_apply, pure_bind]
  refine congrArg pure ?_
  simp only [guardE, natEq_eval, lenB_eval, nonZero32, eqB_eval, litB_eval, dhOptNZ,
    eCaseOpt, v, Expr.eval, Env.get_zero', Env.get_succ', Ext.refl_wk']
  refine acceptKeys_ite_tail r canon h1 h2 dh1 dh2 dh3 _ _ ?_
  cases h4 <;> cases o <;> cases ss <;>
    simp only [dhOptNonZero, bne, guard, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
      Option.map_none, beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  all_goals (try rfl)
  all_goals (split_ifs <;> rfl)

@[expose] def checkProvK (S : Setup) (K : Nat) (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (bundle : PreKeyBundleInput) : OracleComp PrimBaseSpec (Bool × Bool × Bool) := do
  match ← findHonestPrincipalPrim S (principals.take K) bundle.ikB with
  | none => return (false, false, false)
  | some (k, _) =>
    let spkHon ← anyMPrim (fun ((u, _), b) => do
      let p1 ← primQ (.pow8 b.spkPk)
      let p2 ← primQ (.pow8 bundle.spkB)
      return (u == k && p1 == p2)) ((spkBundles.take K).take S.N_dh)
    let pqspkHon := (spkBundles.take K).any (fun ((u, _), b) =>
      u == k && b.pqspkPk == bundle.pqspkB)
    let opkHon ← match bundle.opkB? with
      | none => pure false
      | some (_, opkPk) =>
        anyMPrim (fun ((u, _, _), e) => do
          let p1 ← primQ (.pow8 e.opkPk)
          let p2 ← primQ (.pow8 opkPk)
          return (u == k && p1 == p2)) ((opkEntries.take K).take S.N_dh)
    return (spkHon, opkHon, pqspkHon)

@[simp] theorem checkProvK_eq (K : Nat) (pr : List (Nat × PrincipalEntry))
    (sp : List ((Nat × Nat) × SpkBundleEntry)) (op : List ((Nat × Nat × Nat) × OpkEntry))
    (b : PreKeyBundleInput) (hp : pr.length ≤ K) (h : sp.length ≤ K) (ho : op.length ≤ K) :
    checkProvK S K pr sp op b = checkBundleProvenancePrim S pr sp op b := by
  unfold checkProvK checkBundleProvenancePrim
  rw [List.take_of_length_le hp, List.take_of_length_le h, List.take_of_length_le ho]
  rfl

@[simp] theorem checkProvC_eval {Γ₂ : List PT} [Ext Γ₂ Δ] (bu : Var Γ₂ preKeyBundleTy) :
    (checkProvC S K st bu).eval env =
      checkProvK S K (decPrin (env.get (Ext.wk st)).2.1) (decSpks (env.get (Ext.wk st)).2.2.1)
        (decOpks (env.get (Ext.wk st)).2.2.2.1) (valToPreKeyBundle (env.get (Ext.wk bu))) := by
  unfold checkProvC checkProvK
  simp only [bindV, caseOptV, letV_eval, Comp.eval, findHonestC_eval]
  core_simp [map_eq_bind_pure_comp, bind_assoc, pure_bind]
  simp only [valToPreKeyBundle, bundleOfV]
  refine bind_congr fun f => ?_
  generalize (env.get (Ext.wk st)).2.2.1 = ls
  generalize (env.get (Ext.wk st)).2.2.2.1 = lo
  conv_lhs => rw [decSpks_rt ls, decOpks_rt lo]
  simp only [take_minK, ← List.map_take, anyMPrim_map, List.any_map, Function.comp_def]
  rcases f with _ | ⟨_, _⟩
  · rfl
  simp only [Option.map_some, Prod.map, id]
  refine bind_congr fun _ => ?_
  rcases (env.get (Ext.wk bu)).2.2.2.2.1 with _ | ⟨_, _⟩
  · simp
  · rfl

end Helpers

private theorem partnerC_eval {S : Setup} {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (sV : Var Γ₁ keyIndSessionEntryTy) (rV : Var Γ₂ keyIndRespEntryTy) (env : Env Δ)
    (sE : KeyIndInitiatorEntry S) (rE : KeyIndRespEntry S)
    (hs : env.get (Ext.wk sV) = keyIndSessionEntryToVal sE)
    (hr : env.get (Ext.wk rV) = keyIndRespEntryToVal rE) :
    (partnerC sV rV).eval env = keyIndPartnerPrim sE rE := by
  unfold partnerC keyIndPartnerPrim
  simp only [bindV, Comp.eval, qPow8_eval, getDBytes, seHdr, reHdr, sePeerIk, reRespIk,
    sePeerSpk, reSpk, sePeerOpk, reOpk, sePeerPqspk, rePqspk, hdIkAPk, hdEkAPk, hdKemCt,
    optBytesEq, eLet2, eLet, eCaseOpt, eqB_eval, litB_eval, v, Expr.eval, Env.get_zero',
    Env.get_succ', Ext.step_wk', Ext.refl_wk']
  erw [hs, hr]
  simp only [keyIndSessionEntryToVal, keyIndRespEntryToVal, hdrV]
  refine oc_bind_congr fun _ => oc_bind_congr fun _ => oc_bind_congr fun _ => oc_bind_congr fun _ =>
    oc_bind_congr fun _ => oc_bind_congr fun _ => ?_
  refine bind_congr2 (by cases sE.peerOpkPk? <;> rfl) fun pS =>
    bind_congr2 (by cases rE.opkPk? <;> rfl) fun pR => congrArg pure ?_
  cases sE.peerOpkPk? <;> cases rE.opkPk? <;> rfl

private theorem recordRespC_eval {S : Setup} {K : Nat} {Δ : List PT}
    (pE : Expr pqxdhOps Δ (.prod keyIndRespEntryTy keyIndStateTy)) (env : Env Δ)
    (r : KeyIndRespEntry S) (st : KeyIndState S)
    (hp : pE.eval env = (keyIndRespEntryToVal r, keyIndStateToVal st))
    (hSess : st.sessions.length ≤ K) :
    (recordRespC S K pE).eval env =
      (fun x => keyIndStateToVal x.2) <$> (recordKeyIndRespPrim S r).run st := by
  unfold recordRespC recordKeyIndRespPrim
  simp only [letV_eval, bindV, caseOptV, findMV, Comp.eval, sDrKey96_eval, stSess, seDrRand,
    stUpd, stSecb, stPrin, stSpks, stOpks, stResps, stUsedO, stUsedN, stKyb, stRo, stAdv,
    reUpd, reSid, reRespIk, reSpk, reOpk, rePqspk, reHdr, reSenderHonest, reDrReal,
    reTested, reRevealed, v, Expr.eval, Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', hp,
    keyIndStateToVal, keyIndRespEntryToVal, findML_prim, take_minK,
    List.take_of_length_le (by simpa only [List.length_map] using hSess),
    ← List.map_take, findMPrim_map, StateT.run_bind, StateT.run_get, StateT.run_monadLift,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  refine bind_congr2 ?_ fun fd => ?_
  · refine congrArg (fun p => findMPrim p _) (funext fun se => ?_)
    exact partnerC_eval Var.zero (Var.zero : Var (keyIndRespEntryTy :: _) _) _ se r rfl rfl
  · rcases fd with _ | se
    · simp only [Option.map_none, bind_assoc]
      exact oc_bind_congr fun _ => rfl
    · simp only [Option.map_some, keyIndSessionEntryToVal, pure_bind]
      rfl

section
variable (useRo : Bool) (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
  (st : Var Γ₁ keyIndStateTy) (env : Env Δ) (s : KeyIndState S)
  (hs : env.get (Ext.wk st) = keyIndStateToVal s) (hB : KeyIndListsBounded s K)
include hs hB

theorem initPrinB_eval (uV : Var Γ₂ .nat) (u : Fin S.N_id) (hu : env.get (Ext.wk uV) = u.val) :
    (initPrinB K st uV).eval env = encRS <$> (pqxdhKeyIndImplPrim useRo S (.initPrin u)).run s := by
  unfold initPrinB
  core_simp [hs, hu, List.take_of_length_le, hB.principals_le]
  simp only [pqxdhKeyIndImplPrim]
  by_cases h : (s.principals.any fun x => x.1 == ↑u) = true <;> simp [h, encRS, keyIndRespToVal, keyIndRenc, liftM,
    sampleScalar32]

theorem genOpkB_eval (xV : Var Γ₂ (.prod .nat (.prod .nat .nat))) (u : Fin S.N_id) (j : Fin S.N_recv)
    (o : Fin S.N_opk)
    (hx : env.get (Ext.wk xV) = (u.val, (j.val, o.val))) :
    (genOpkB K st xV).eval env = encRS <$> (pqxdhKeyIndImplPrim useRo S (.genOPK u j o)).run s := by
  unfold genOpkB
  core_simp [hs, hx, List.take_of_length_le, hB.opkEntries_le]
  simp only [pqxdhKeyIndImplPrim, nat3_beq]
  by_cases h : (s.opkEntries.any fun x => x.1.1 == ↑u && (x.1.2.1 == ↑j && x.1.2.2 == ↑o)) = true <;>
    simp [h, encRS, keyIndRespToVal, keyIndRenc, liftM, sampleScalar32]

theorem corruptB_eval (uV : Var Γ₂ .nat) (u : Fin S.N_id) (hu : env.get (Ext.wk uV) = u.val) :
    (corruptB K st uV).eval env = encRS <$> (pqxdhKeyIndImplPrim useRo S (.corruptIK u)).run s := by
  unfold corruptB
  core_simp [hs, hu, List.take_of_length_le, hB.principals_le]
  simp only [pqxdhKeyIndImplPrim]
  rcases hf : s.principals.find? (fun x => x.1 == ↑u) with _ | ⟨_, _⟩
  · simp [hf, encRS, keyIndRespToVal, keyIndRenc]
  · simp [Function.comp_def, hf, encRS, keyIndRespToVal, keyIndRenc, List.map_map]
    intro _ _ _
    split_ifs <;> rfl

omit hB in
theorem registerB_eval (skV : Var Γ₂ (B 32)) (sk : Bytes) (hsk : env.get (Ext.wk skV) = sk) :
    (registerB st skV).eval env = encRS <$> (pqxdhKeyIndImplPrim useRo S (.registerKey sk)).run s := by
  unfold registerB
  core_simp [hs, hsk]
  erw [hsk]
  simp only [pqxdhKeyIndImplPrim]
  by_cases h : sk.length = 32 <;> simp [h, encRS, keyIndRespToVal, keyIndRenc, liftM]

theorem genSpkB_eval (xV : Var Γ₂ (.prod .nat .nat)) (u : Fin S.N_id) (j : Fin S.N_recv)
    (hx : env.get (Ext.wk xV) = (u.val, j.val)) :
    (genSpkB K st xV).eval env = encRS <$> (pqxdhKeyIndImplPrim useRo S (.genSPK u j)).run s := by
  unfold genSpkB
  core_simp [hs, hx, List.take_of_length_le, hB.principals_le, hB.spkBundles_le]
  simp only [pqxdhKeyIndImplPrim, nat2_beq]
  by_cases h : (s.spkBundles.any fun x => x.1.1 == ↑u && x.1.2 == ↑j) = true
  · simp [h, encRS, keyIndRespToVal, keyIndRenc]
  · rcases hf : s.principals.find? (fun x => x.1 == ↑u) with _ | ⟨_, _⟩
    · simp [h, hf, encRS, keyIndRespToVal, keyIndRenc]
    · simp [h, hf, encRS, keyIndRespToVal, keyIndRenc, bundleV, liftM, sampleScalar32, sampleKemKeyGenPrim, encodeEC,
        encodeKEM]

theorem revealSpkB_eval (xV : Var Γ₂ (.prod .nat .nat)) (u : Fin S.N_id) (j : Fin S.N_recv)
    (hx : env.get (Ext.wk xV) = (u.val, j.val)) :
    (revealSpkB K st xV).eval env = encRS <$> (pqxdhKeyIndImplPrim useRo S (.revealSpkSk u j)).run s := by
  unfold revealSpkB
  core_simp [hs, hx, List.take_of_length_le, hB.spkBundles_le]
  simp only [pqxdhKeyIndImplPrim, nat2_beq]
  rcases hf : s.spkBundles.find? (fun x => x.1.1 == ↑u && x.1.2 == ↑j) with _ | ⟨_, _⟩
  · simp [hf, encRS, keyIndRespToVal, keyIndRenc]
  · simp [hf, encRS, keyIndRespToVal, keyIndRenc]
    intro _ _ _ _
    split_ifs <;> rfl

theorem roB_eval (secV : Var Γ₂ (B 192)) (sec : Bytes) (hsec : env.get (Ext.wk secV) = sec) :
    (roB useRo K st secV).eval env = encRS <$> (pqxdhKeyIndImplPrim useRo S (.roQuery sec)).run s := by
  unfold roB
  cases useRo
  · simp [Comp.eval, Expr.eval, rs, rNone, v, hs, pqxdhKeyIndImplPrim, encRS, keyIndRespToVal, keyIndRenc]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    unfold hkdfOrRoC
    core_simp [hs, hsec, List.take_of_length_le, hB.roCache_le]
    simp only [pqxdhKeyIndImplPrim, evalHkdfOrRoPrim]
    rcases hf : s.roCache.find? (fun x => x.1 == sec) with _ | ⟨_, _⟩ <;> simp [hf, encRS, keyIndRespToVal,
      keyIndRenc, drKeyV]

theorem revealDhB_eval :
    (revealDhB useRo K st).eval env = encRS <$> (pqxdhKeyIndImplPrim useRo S .revealDhSecrets).run s := by
  unfold revealDhB
  cases useRo
  · simp only [Bool.false_eq_true, ↓reduceIte]
    core_simp [hs, List.take_of_length_le, hB.principals_le, hB.spkBundles_le, hB.opkEntries_le, hB.sessions_le]
    simp [pqxdhKeyIndImplPrim, encRS, keyIndRespToVal, keyIndRenc]
  · simp [Comp.eval, Expr.eval, rs, rNone, v, hs, pqxdhKeyIndImplPrim, encRS, keyIndRespToVal, keyIndRenc]

theorem testB_eval (sidV : Var Γ₂ sessionIdTy) (sid : SessionId S)
    (hsid : env.get (Ext.wk sidV) = sessionIdToVal sid) :
    (testB K st sidV).eval env = encRS <$> (pqxdhKeyIndImplPrim useRo S (.testSession sid)).run s := by
  unfold testB
  core_simp [hs, hsid, List.take_of_length_le, hB.sessions_le, hB.respSessions_le]
  simp only [pqxdhKeyIndImplPrim, isKeyIndSessionTestable]
  rcases h1 : s.sessions.find? (fun e => e.sid == sid) with _ | e
  · rcases h2 : s.respSessions.find? (fun r => r.sid == sid) with _ | r
    · simp [h1, h2, encRS, keyIndRespToVal, keyIndRenc]
    · simp [h1, h2]
      cases hf : r.senderHonest
      · simp [encRS, keyIndRespToVal, keyIndRenc]
      cases ht : r.tested
      · cases hr : r.revealed
        · simp [encRS, keyIndRespToVal, keyIndRenc, drKeyV]
          exact ⟨by split_ifs <;> rfl, fun _ _ => by split_ifs <;> rfl⟩
        · simp [encRS, keyIndRespToVal, keyIndRenc]
      · simp [encRS, keyIndRespToVal, keyIndRenc]
  · simp [h1]
    cases hf : e.fresh
    · simp [encRS, keyIndRespToVal, keyIndRenc]
    cases ht : e.tested
    · cases hr : e.revealed
      · simp [encRS, keyIndRespToVal, keyIndRenc, drKeyV]
        exact ⟨by split_ifs <;> rfl, fun _ _ => by split_ifs <;> rfl⟩
      · simp [encRS, keyIndRespToVal, keyIndRenc]
    · simp [encRS, keyIndRespToVal, keyIndRenc]

theorem revealB_eval (sidV : Var Γ₂ sessionIdTy) (sid : SessionId S)
    (hsid : env.get (Ext.wk sidV) = sessionIdToVal sid) :
    (revealB K st sidV).eval env = encRS <$> (pqxdhKeyIndImplPrim useRo S (.revealSessionKey sid)).run s := by
  unfold revealB
  core_simp [hs, hsid, List.take_of_length_le, hB.sessions_le, hB.respSessions_le]
  simp only [pqxdhKeyIndImplPrim]
  rcases h1 : s.sessions.find? (fun e => e.sid == sid) with _ | e
  · rcases h2 : s.respSessions.find? (fun r => r.sid == sid) with _ | r
    · simp [h1, h2, encRS, keyIndRespToVal, keyIndRenc]
    · simp [h1, h2]
      cases ht : r.tested
      · simp [encRS, keyIndRespToVal, keyIndRenc, drKeyV]
        intro _ _; split_ifs <;> rfl
      · simp [encRS, keyIndRespToVal, keyIndRenc]
  · simp [h1]
    cases ht : e.tested
    · simp [encRS, keyIndRespToVal, keyIndRenc, drKeyV]
      intro _ _; split_ifs <;> rfl
    · simp [encRS, keyIndRespToVal, keyIndRenc]

private theorem initiateC_eval (opk : Bool) (xV : Var Γ₂ initQTy) (u : Fin S.N_id) (iVal : Nat)
    (sid : SessionId S) (b : PreKeyBundleInput)
    (hx : env.get (Ext.wk xV) = (u.val, (iVal, preKeyBundleToVal b)))
    (hsidEq : (if opk then (Sum.inl (u.val, iVal) : sessionIdTy.denote)
        else Sum.inr (Sum.inl (u.val, iVal))) = sessionIdToVal sid) :
    (initiateC useRo S K opk st xV).eval env =
      encRS <$> (runKeyIndInitiatePrim useRo S sid u b).run s := by
  unfold initiateC initFinishC
  have hSidEval : (initSidE opk (Expr.var (Ext.wk xV).succ)).eval (.cons (preKeyBundleToVal b) env) =
      sessionIdToVal sid := by
    cases opk <;>
      simp only [initSidE, ↓reduceIte, Bool.false_eq_true, Expr.eval, Env.get_succ', hx] at hsidEq ⊢ <;>
      exact hsidEq
  simp only [letV_eval, bindV, caseOptV, Comp.eval, koskBundleOkC_eval, resolveSigPkC_eval,
    hkdfOrRoC_eval, honestPeerC_eval, checkProvC_eval, findHonestC_eval,
    v, Expr.eval, Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', hs, hx]
  simp only [hSidEval]
  have hSidMap : ∀ (x : KeyIndInitiatorEntry S),
      sidEqV (keyIndSessionEntryToVal x).1 (sessionIdToVal sid) = (x.sid == sid) :=
    fun x => sidEqV_enc x.sid sid
  simp only [eAny, eFind, stSess, stPrin, stSpks, stOpks, stResps, stAdv,
    seSid, natEq_eval, sidEq_eval, buIkB, buSpkB, buSpkSig, buPqspkB, buPqspkSig,
    buOpkB, optFst, optSnd, peSecIKA0, getDBytes, eCaseOpt, litB_eval,
    sBytes32_eval, qSigVerify_eval, qKemEncaps_eval, qX25519Base_eval, qX25519_eval,
    encEC_eval, encKEM_eval, buildSecretsE_eval,
    v, Expr.eval, Env.get_zero', Env.get_succ', Ext.refl_wk', hs, hx,
    keyIndStateToVal, List.take_of_length_le, hB.sessions_le, hB.principals_le,
    hB.advKeys_le, List.length_map, List.any_map, List.find?_map, Function.comp_def, hSidMap]
  rw [decPrin_enc, decSpks_enc, decOpks_enc', decRo_enc]
  simp only [List.take_of_length_le hB.principals_le, List.take_of_length_le hB.spkBundles_le,
    List.take_of_length_le hB.opkEntries_le,
    evalHkdfOrRoK_eq _ _ _ _ hB.roCache_le,
    checkProvK_eq _ _ _ _ _ _ hB.principals_le hB.spkBundles_le hB.opkEntries_le]
  unfold runKeyIndInitiatePrim
  simp only [StateT.run_bind, StateT.run_get, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply]
  by_cases h1 : s.sessions.any (fun e => e.sid == sid) = true
  · simp [h1, rs, rNone, Expr.eval, hs, encRS, keyIndRespToVal, keyIndRenc, keyIndStateToVal]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    rcases hf : s.principals.find? (fun x => x.1 == u.val) with _ | ⟨_, uE⟩
    · simp [hf, rs, rNone, Expr.eval, hs, encRS, keyIndRespToVal, keyIndRenc, keyIndStateToVal]
    · rcases b with ⟨bik, bsid, bspk, bspksig, bopk, bpqid, bpqpk, bpqsig⟩
      simp only [hf, Option.map_some, Prod.map, id, preKeyBundleToVal, bundleV, valToPreKeyBundle,
        bundleOfV, principalEntryToVal, StateT.run_bind, StateT.run_monadLift, liftM,
        sampleScalar32, sampleCoins32, bind_assoc, pure_bind]
      refine oc_bind_congr fun ok => ?_
      cases ok with
      | false =>
        simp [rs, rNone, Expr.eval, hs, encRS, keyIndRespToVal, keyIndRenc, keyIndStateToVal]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          StateT.run_monadLift, bind_assoc, pure_bind]
        refine oc_bind_congr fun ekSk => oc_bind_congr fun coins => oc_bind_congr fun spk =>
          oc_bind_congr fun v1 => oc_bind_congr fun v2 => ?_
        by_cases hv : (v1 && v2) = true
        swap
        · simp only [Bool.not_eq_true] at hv
          simp [hv, rs, rNone, Expr.eval, hs, encRS, keyIndRespToVal, keyIndRenc, keyIndStateToVal]
        · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            StateT.run_monadLift, bind_assoc, pure_bind]
          refine oc_bind_congr fun kr => ?_
          rcases kr with _ | ⟨ss, kemCt⟩
          · simp [rs, rNone, Expr.eval, hs, encRS, keyIndRespToVal, keyIndRenc, keyIndStateToVal]
          · simp only [StateT.run_bind, StateT.run_monadLift, bind_assoc, pure_bind]
            refine oc_bind_congr fun ekPk => oc_bind_congr fun dh1 => oc_bind_congr fun dh2 =>
              oc_bind_congr fun dh3 => ?_
            refine bind_congr2 (by cases bopk <;> rfl) fun dh4r =>
              bind_congr2 (by cases bopk <;> rfl) fun dr =>
              oc_bind_congr fun hp => oc_bind_congr fun prov => ?_
            simp only [findMV, Comp.eval, isSomeE, findML_prim, take_minK,
              Expr.eval, Env.get_zero', Env.get_succ', hs, keyIndStateToVal,
              ← List.map_take, findMPrim_map,
              List.take_of_length_le hB.respSessions_le,
              map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
            refine bind_congr2 (m := OracleComp PrimBaseSpec) ?_ fun fd => ?_
            · refine congrArg (fun p => findMPrim p _) (funext fun rE => ?_)
              exact partnerC_eval (Var.zero : Var (keyIndSessionEntryTy :: _) _) Var.zero _ _ rE
                (by cases bopk <;> cases hp <;> rfl) rfl
            · rcases fd with _ | rE
              · simp only [Option.map_none, sDrKey96_eval, StateT.run_bind, StateT.run_monadLift,
                  StateT.run_set, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
                refine oc_bind_congr fun drr => oc_bind_congr fun fh => ?_
                cases fh <;> cases bopk <;> cases hp <;>
                  simp [rs, rInitUnfresh, rHdr, stUpd, stSecb, stUsedO, stUsedN, stKyb,
                    seUpd, seHonestPeer, sePeerIk, sePeerSpk, sePeerOpk, sePeerPqspk, seSpkHon,
                    seOpkHon, sePqspkHon, seEkASk, seFresh, seDrReal, seHdr, seTested, seRevealed,
                    Expr.eval, hs, encRS, keyIndRespToVal, keyIndRenc, keyIndStateToVal,
                    keyIndSessionEntryToVal, drKeyV, hdrV, sidV]
              · simp only [Option.map_some, keyIndRespEntryToVal, StateT.run_bind,
                  StateT.run_monadLift, StateT.run_set, bind_assoc, pure_bind]
                refine oc_bind_congr fun fh => ?_
                cases fh <;> cases bopk <;> cases hp <;>
                  simp [rs, rInitUnfresh, rHdr, stUpd, stSecb, stUsedO, stUsedN, stKyb,
                    seUpd, seHonestPeer, sePeerIk, sePeerSpk, sePeerOpk, sePeerPqspk, seSpkHon,
                    seOpkHon, sePqspkHon, seEkASk, seFresh, seDrReal, seHdr, seTested, seRevealed,
                    Expr.eval, hs, encRS, keyIndRespToVal, keyIndRenc, keyIndStateToVal,
                    keyIndSessionEntryToVal, drKeyV, hdrV, sidV]

theorem initiateOpkB_eval (xV : Var Γ₂ initQTy) (u : Fin S.N_id) (i : Fin S.N_send_opk)
    (b : PreKeyBundleInput) (hx : env.get (Ext.wk xV) = (u.val, (i.val, preKeyBundleToVal b))) :
    (initiateOpkB useRo S K st xV).eval env = encRS <$> (pqxdhKeyIndImplPrim useRo S (.initiateOPK u i b)).run s := by
  unfold initiateOpkB pqxdhKeyIndImplPrim
  simp only [Comp.eval, isSomeE, buOpkB, rs, rNone, v, Expr.eval, hs, hx, preKeyBundleToVal,
    bundleV, StateT.run_bind, StateT.run_get, pure_bind]
  rcases hb : b.opkB? with _ | ⟨_, _⟩
  · simp only [Bool.not_false, ↓reduceIte, Option.isNone_none, StateT.run_pure, encRS,
      keyIndRespToVal, keyIndRenc, map_pure]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isNone_some]
    exact initiateC_eval useRo S K st env s hs hB true xV u i.val (.sendOPK u i) b
      (by simpa [preKeyBundleToVal, bundleV, hb] using hx) rfl

theorem initiateNoOpkB_eval (xV : Var Γ₂ initQTy) (u : Fin S.N_id) (i : Fin S.N_send_no_opk)
    (b : PreKeyBundleInput) (hx : env.get (Ext.wk xV) = (u.val, (i.val, preKeyBundleToVal b))) :
    (initiateNoOpkB useRo S K st xV).eval env = encRS <$>
    (pqxdhKeyIndImplPrim useRo S (.initiateNoOPK u i b)).run s := by
  unfold initiateNoOpkB pqxdhKeyIndImplPrim
  simp only [Comp.eval, isSomeE, buOpkB, rs, rNone, v, Expr.eval, hs, hx, preKeyBundleToVal,
    bundleV, StateT.run_bind, StateT.run_get, pure_bind]
  rcases hb : b.opkB? with _ | ⟨_, _⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none]
    exact initiateC_eval useRo S K st env s hs hB false xV u i.val (.sendNoOPK u i) b
      (by simpa [preKeyBundleToVal, bundleV, hb] using hx) rfl
  · simp only [↓reduceIte, Option.isSome_some, StateT.run_pure, encRS, keyIndRespToVal, keyIndRenc,
      map_pure]

theorem acceptOpkB_eval (xV : Var Γ₂ accQTy) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (h : HandshakeHdr) (hx : env.get (Ext.wk xV) = (k.val, (j.val, (o.val, handshakeHdrToVal h)))) :
    (acceptOpkB useRo S K st xV).eval env = encRS <$> (pqxdhKeyIndImplPrim useRo S (.acceptOPK k j o h)).run s := by
  unfold acceptOpkB
  simp only [bindV, letV_eval, caseOptV, Comp.eval, koskSenderOkC_eval, acceptKeysC_eval, hkdfOrRoC_eval,
    findHonestC_eval]
  core_simp [hs, hx, take_minK, hB.opkEntries_le, hB.respSessions_le, List.take_of_length_le, hB.principals_le,
    hB.spkBundles_le,
    hB.usedRecvOPK_le, hB.usedKyberTriples_le, hB.roCache_le, hB.advKeys_le, decPrin_enc, decRo_enc, evalHkdfOrRoK_eq,
    acceptKeysPrim_eq]
  erw [hx]
  rw [decPrin_enc, decRo_enc]
  simp only [evalHkdfOrRoK_eq _ _ _ _ hB.roCache_le, List.take_of_length_le hB.principals_le]
  obtain ⟨ikA, ekA, sId, oId, pqId, kemCt⟩ := h
  simp only [pqxdhKeyIndImplPrim, handshakeHdrToVal, hdrV, valToHandshakeHdr, hdrOfV]
  have hu : (s.usedRecvOPK.any fun x =>
    ↑k == x.1 && (↑j == x.2.1 && ↑o == x.2.2)) = s.usedRecvOPK.contains (↑k, ↑j, ↑o) := by
    rw [List.contains_eq_any_beq]; congr 1
  simp only [hu]
  rcases oId with _ | oid
  · simp [encRS, keyIndRespToVal, keyIndRenc]
  by_cases hg : (sId == UInt32.ofNat ↑j && pqId == UInt32.ofNat ↑j && oid == UInt32.ofNat ↑o && ikA.length == 32 &&
    ekA.length == 32) = true
  swap
  · simp only [Bool.not_eq_true] at hg; simp [hg, encRS, keyIndRespToVal, keyIndRenc]
  by_cases h1 : (↑k, ↑j, ↑o) ∈ s.usedRecvOPK
  · simp [hg, h1, encRS, keyIndRespToVal, keyIndRenc]
  simp [hg, h1, liftM]
  refine oc_bind_congr fun ok => ?_
  cases ok
  · simp [encRS, keyIndRespToVal, keyIndRenc]
  rcases hk : s.principals.find? (fun x => x.1 == ↑k) with _ | ⟨_, kE⟩
  · simp [hk, encRS, keyIndRespToVal, keyIndRenc]
  rcases hb : s.spkBundles.find? (fun x => x.1.1 == ↑k && x.1.2 == ↑j) with _ | ⟨_, bE⟩
  · simp [hk, hb, nat2_beq, encRS, keyIndRespToVal, keyIndRenc]
  rcases ho : s.opkEntries.find? (fun x => x.1.1 == ↑k && (x.1.2.1 == ↑j && x.1.2.2 == ↑o)) with _ | ⟨_, oE⟩
  · simp [hk, hb, ho, nat2_beq, nat3_beq, encRS, keyIndRespToVal, keyIndRenc]
  simp [hk, hb, ho, nat2_beq, nat3_beq]
  by_cases hc : oE.consumed = true
  · simp [hc, encRS, keyIndRespToVal, keyIndRenc]
  simp [hc, StateT.run_bind, StateT.run_monadLift, checkAndMarkKyberBaseKeySeen]
  refine oc_bind_congr fun acc => ?_
  rcases acc with _ | _
  · simp [encRS, keyIndRespToVal, keyIndRenc]
  simp only [Option.map_some, StateT.run_bind, StateT.run_monadLift,
    map_eq_bind_pure_comp, bind_assoc, pure_bind]
  refine oc_bind_congr fun ss => ?_
  rcases ss with _ | ssV
  · simp [encRS, keyIndRespToVal, keyIndRenc]
  simp only [buildSecrets, StateT.run_bind, StateT.run_monadLift, StateT.run_set,
    bind_assoc, pure_bind]
  refine oc_bind_congr fun _ => oc_bind_congr fun _ => oc_bind_congr fun _ => oc_bind_congr fun _ =>
    oc_bind_congr fun dr => oc_bind_congr fun sh => ?_
  let st1 : KeyIndState S := { s with
    opkEntries := s.opkEntries.map (fun x =>
      if x.1 = (k.val, j.val, o.val) then (x.1, { x.2 with consumed := true }) else x)
    usedRecvOPK := (k.val, j.val, o.val) :: s.usedRecvOPK
    seenKyberBaseKeys := (if (k.val, pqId, sId, ekA) ∈ s.seenKyberBaseKeys then (false, s.seenKyberBaseKeys)
      else (true, (k.val, pqId, sId, ekA) :: s.seenKyberBaseKeys)).2
    roCache := dr.2 }
  let rEnt : KeyIndRespEntry S := {
    sid := .recvOPK k j o, respIkPk := kE.ikAPk, spkPk := bE.spkPk,
    opkPk? := some oE.opkPk, pqspkPk := bE.pqspkPk,
    hdr := ⟨ikA, ekA, sId, some oid, pqId, kemCt⟩,
    senderHonest := sh.isSome, drKeyReal := dr.1, drKeyRand := dr.1 }
  rw [recordRespC_eval _ _ rEnt st1 (by
    refine Prod.ext (by cases sh <;> simp [rEnt, Expr.eval, hx, handshakeHdrToVal,
        keyIndRespEntryToVal, sidV, hdrV, drKeyV]) ?_
    simp [st1, Expr.eval, keyIndStateToVal, List.map_map, Function.comp_def, opkEntryToVal]
    intro _ _ _ _ _; split_ifs <;> rfl) hB.sessions_le]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  refine oc_bind_congr fun x => oc_bind_congr fun sh2 => ?_
  cases sh2 <;> simp [encRS, keyIndRespToVal, keyIndRenc, drKeyV]

theorem acceptNoOpkB_eval (xV : Var Γ₂ accQTy) (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (h : HandshakeHdr) (hx : env.get (Ext.wk xV) = (k.val, (j.val, (l.val, handshakeHdrToVal h)))) :
    (acceptNoOpkB useRo S K st xV).eval env = encRS <$>
    (pqxdhKeyIndImplPrim useRo S (.acceptNoOPK k j l h)).run s := by
  unfold acceptNoOpkB
  simp only [bindV, letV_eval, caseOptV, Comp.eval, koskSenderOkC_eval, acceptKeysC_eval, hkdfOrRoC_eval,
    findHonestC_eval]
  core_simp [hs, hx, take_minK, hB.opkEntries_le, hB.respSessions_le, List.take_of_length_le, hB.principals_le,
    hB.spkBundles_le,
    hB.usedRecvNoOPK_le, hB.usedKyberTriples_le, hB.roCache_le, hB.advKeys_le, decPrin_enc, decRo_enc,
    evalHkdfOrRoK_eq, acceptKeysPrim_eq]
  erw [hx]
  rw [decPrin_enc, decRo_enc]
  simp only [evalHkdfOrRoK_eq _ _ _ _ hB.roCache_le, List.take_of_length_le hB.principals_le]
  obtain ⟨ikA, ekA, sId, oId, pqId, kemCt⟩ := h
  simp only [pqxdhKeyIndImplPrim, handshakeHdrToVal, hdrV, valToHandshakeHdr, hdrOfV]
  have hu : (s.usedRecvNoOPK.any fun x =>
    ↑k == x.1 && (↑j == x.2.1 && ↑l == x.2.2)) = s.usedRecvNoOPK.contains (↑k, ↑j, ↑l) := by
    rw [List.contains_eq_any_beq]; congr 1
  simp only [hu]
  rcases oId with _ | oid
  swap
  · simp [encRS, keyIndRespToVal, keyIndRenc]
  by_cases hg : (sId == UInt32.ofNat ↑j && pqId == UInt32.ofNat ↑j && ikA.length == 32 && ekA.length == 32) = true
  swap
  · simp only [Bool.not_eq_true] at hg; simp [hg, encRS, keyIndRespToVal, keyIndRenc]
  by_cases h1 : (↑k, ↑j, ↑l) ∈ s.usedRecvNoOPK
  · simp [hg, h1, encRS, keyIndRespToVal, keyIndRenc]
  simp [hg, h1, liftM]
  refine oc_bind_congr fun ok => ?_
  cases ok
  · simp [encRS, keyIndRespToVal, keyIndRenc]
  rcases hk : s.principals.find? (fun x => x.1 == ↑k) with _ | ⟨_, kE⟩
  · simp [hk, encRS, keyIndRespToVal, keyIndRenc]
  rcases hb : s.spkBundles.find? (fun x => x.1.1 == ↑k && x.1.2 == ↑j) with _ | ⟨_, bE⟩
  · simp [hk, hb, nat2_beq, encRS, keyIndRespToVal, keyIndRenc]
  simp [hk, hb, nat2_beq, StateT.run_bind, StateT.run_monadLift, checkAndMarkKyberBaseKeySeen]
  refine oc_bind_congr fun acc => ?_
  rcases acc with _ | _
  · simp [encRS, keyIndRespToVal, keyIndRenc]
  simp only [Option.map_some, StateT.run_bind, StateT.run_monadLift,
    map_eq_bind_pure_comp, bind_assoc, pure_bind]
  refine oc_bind_congr fun ss => ?_
  rcases ss with _ | ssV
  · simp [encRS, keyIndRespToVal, keyIndRenc]
  simp only [buildSecrets, StateT.run_bind, StateT.run_monadLift, StateT.run_set,
    bind_assoc, pure_bind]
  refine oc_bind_congr fun _ => oc_bind_congr fun _ => oc_bind_congr fun _ =>
    oc_bind_congr fun dr => oc_bind_congr fun sh => ?_
  let st1 : KeyIndState S := { s with
    usedRecvNoOPK := (k.val, j.val, l.val) :: s.usedRecvNoOPK
    seenKyberBaseKeys := (if (k.val, pqId, sId, ekA) ∈ s.seenKyberBaseKeys then (false, s.seenKyberBaseKeys)
      else (true, (k.val, pqId, sId, ekA) :: s.seenKyberBaseKeys)).2
    roCache := dr.2 }
  let rEnt : KeyIndRespEntry S := {
    sid := .recvNoOPK k j l, respIkPk := kE.ikAPk, spkPk := bE.spkPk,
    opkPk? := none, pqspkPk := bE.pqspkPk,
    hdr := ⟨ikA, ekA, sId, none, pqId, kemCt⟩,
    senderHonest := sh.isSome, drKeyReal := dr.1, drKeyRand := dr.1 }
  rw [recordRespC_eval _ _ rEnt st1 (by
    refine Prod.ext (by cases sh <;> simp [rEnt, Expr.eval, hx, handshakeHdrToVal,
        keyIndRespEntryToVal, sidV, hdrV, drKeyV]) ?_
    simp [st1, Expr.eval, keyIndStateToVal]) hB.sessions_le]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  refine oc_bind_congr fun x => oc_bind_congr fun sh2 => ?_
  cases sh2 <;> simp [encRS, keyIndRespToVal, keyIndRenc, drKeyV]

end

end SignalPqxdh.Security.ReductionDsl.KeyInd
