/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileCodec2PW  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqCodecSz  -- proof-setup: allow-public-import

/-!
# Tight `pqCodecSz` word-length bounds for two-stage handle-pre (`CompileCodec2PWSz`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompileCodec2PWSz

open OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram TwoStageWireSpec wordBits)
open _root_.ReductionDsl (GameCodec Iface Ops Sig SigCodec TwoStageCostedReduction Ty pqAtomicSig)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW numRegs wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWordCodecIface (OutWord)
open Computational.Proofs.WordRAM.Compile.PqCodecSz (SerSzTy pqCodecSz pqCodecSz_serOKP pqCodecSz_tS)
open Computational.Proofs.WordRAM.Compile.QueryCodec (NoNatTbl looseWordEnc_length)
open Computational.Proofs.WordRAM.Compile.CompileSim (SerOKP)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PP (CodecHoles2PPNYB)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PW (codecRC2PW CodecHoles2PWNYB)

theorem forall₂_flatten_length_le_two {α : Type} {R : α → List Nat → Prop} {f : α → List Nat}
    (hf : ∀ x ws, R x ws → ws.length ≤ 2 * (f x).length) :
    ∀ {l : List α} {cs : List (List Nat)}, List.Forall₂ R l cs → cs.flatten.length ≤ 2 * (l.flatMap f).length
  | [], [], _ => by simp
  | x :: xs, c :: cs, .cons hx hxs => by
    have := hf x c hx; have := forall₂_flatten_length_le_two hf hxs
    simp only [List.flatten_cons, List.flatMap_cons, List.length_append]; omega

theorem outWord_words {S : Sig} [SigCodec S] {w : Nat} (hw : 0 < w) {t : Ty S} {v : t.denote}
    {us : List Nat} (h : OutWord w t (us.flatMap (wordBits w)) v) :
    ∃ ws, t.LooseWordEnc w v ws ∧ us.length = ws.length := by
  obtain ⟨ws, heq, hl⟩ := h
  have e := congrArg List.length heq
  rw [DslWordCodecProofs.flatMap_wordBits_length, DslWordCodecProofs.flatMap_wordBits_length] at e
  exact ⟨ws, hl, Nat.eq_of_mul_eq_mul_right hw e⟩

theorem outWord_words_eq {S : Sig} [SigCodec S] {w : Nat} (hw : 0 < w) {t : Ty S} (hno : NoNatTbl t)
    {v : t.denote} {us : List Nat} (h : OutWord w t (us.flatMap (wordBits w)) v) :
    us.length = (t.wordEnc w v).length := by
  obtain ⟨ws, hl, e⟩ := outWord_words hw h; rw [e, looseWordEnc_length hw t hno v ws hl]

@[expose] def noNatTblB {S : Sig} : Ty S → Bool
  | .base _ | .unit | .bool => true | .nat | .tbl _ => false
  | .opt t | .list t => noNatTblB t | .prod t u | .sum t u => noNatTblB t && noNatTblB u

theorem noNatTblB_sound {S : Sig} : ∀ (t : Ty S), noNatTblB t = true → NoNatTbl t
  | .base _, _ | .unit, _ | .bool, _ => trivial
  | .nat, h | .tbl _, h => by simp [noNatTblB] at h
  | .opt t, h | .list t, h => noNatTblB_sound t h
  | .prod t u, h | .sum t u, h => by simp only [noNatTblB, Bool.and_eq_true] at h; exact ⟨noNatTblB_sound t h.1, noNatTblB_sound u h.2⟩

theorem pqCodecSz_hK {w kS : Nat} (hw : 0 < w) {t : Ty pqAtomicSig} (hno : NoNatTbl t)
    (P : t.denote → Prop) (hk : ∀ v, P v → (t.wordEnc w v).length ≤ kS) :
    ∀ v (us : List Nat), P v → (OutWord w t (us.flatMap (wordBits w)) v ∧ ValFitsW w sEnc t v) → us.length ≤ kS :=
  fun v _ hP hO => by rw [outWord_words_eq hw hno hO.1]; exact hk v hP

theorem pqCodecSz_hKw (w kD kS : Nat) : kS ≤ (pqCodecSz w kD kS).tS := by rw [pqCodecSz_tS]; omega

theorem pqCodecSz_serOKPW {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w kD kS : Nat} (hw : 0 < w) {t : Ty pqAtomicSig}
    (ht : SerSzTy t) (hno : NoNatTbl t) (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : Nat)
    (P : t.denote → Prop) (hk : ∀ v, P v → (t.wordEnc w v).length ≤ kS)
    (hblk : BlockAt p o ((pqCodecSz w kD kS).ser t o)) :
    SerOKP (spec := spec) w M sEnc p o ((pqCodecSz w kD kS).serLen t) HB Hmax
      (pqCodecSz w kD kS).tS t P (fun bs v => OutWord w t bs v ∧ ValFitsW w sEnc t v) ∧
    kS ≤ (pqCodecSz w kD kS).tS ∧
    ∀ v (us : List Nat), P v → (OutWord w t (us.flatMap (wordBits w)) v ∧ ValFitsW w sEnc t v) → us.length ≤ kS :=
  ⟨pqCodecSz_serOKP hw ht M p o HB Hmax P hk hblk, pqCodecSz_hKw w kD kS, pqCodecSz_hK hw hno P hk⟩

theorem CodecHoles2PPNYB.toPW {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Q_in : G.Domain → Prop} {YOK : rIn2.denote → Prop}
    {E : ExtCode O} {EC : ExtCodeC O I} {R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out}
    {ccI ccP ccC ccR ccO ccF : CodecCode S} {FB HB dst xI xP xC xR xO xF Δ Kw : Nat}
    {ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote aIn.denote aOut.denote out.denote}
    {Reach1 Reach2 : Nat → R.σ.denote → Prop} {ReachP : R.π.denote → R.σ.denote → Prop}
    {q₁ q₂ : Nat} {x : rIn.denote}
    (h : CodecHoles2PPNYB B w M enc A Q_in YOK E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Δ ws Reach1 Reach2 ReachP q₁ q₂ x)
    (hKw : Kw ≤ ccP.tS)
    (serPreW : ∀ n t s, Q_in t → n < q₁ → Reach1 (n + 1) s →
      ∃ (P_out : (ReductionDsl.Ty.sum Cd.R ch).denote → Prop) (Out : List Bool → (ReductionDsl.Ty.sum Cd.R ch).denote → Prop),
        (∀ r s', Sum.inl (r, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) → P_out (.inl r)) ∧
        (∀ c pv s', Sum.inr (c, pv, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) → P_out (.inr c)) ∧
        SerOKP (spec := wireSpec I) w M enc
          (compilePhase w E EC (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw).pre R.handlePre)
          (ccP.desLen Cd.Q + 5 + compLen E EC R.handlePre + 15 + 2) (ccP.serLen (.sum Cd.R ch)) HB
          (Hmax HB Δ (q₁ + q₂ + 1)) ccP.tS (.sum Cd.R ch) P_out Out ∧
        (∀ bs r s', Sum.inl (r, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
          Out bs (.inl r) → ∃ resp, bs = wordBits w 0 ++ resp ∧ ws.game.decR t (resp ++ List.replicate (w - 1) false) = Cd.rdec t r) ∧
        (∀ bs c pv s', Sum.inr (c, pv, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
          Out bs (.inr c) → ∃ chBits, bs = wordBits w 1 ++ chBits ∧ ws.cCh.decodeOut (chBits ++ List.replicate (w - 1) false) = c) ∧
        (∀ v (us : List Nat), P_out v → Out (us.flatMap (wordBits w)) v → us.length ≤ Kw)) :
    CodecHoles2PWNYB B w M enc A Q_in YOK E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Δ Kw ws Reach1 Reach2 ReachP q₁ q₂ x :=
  { h with hKw := hKw, serPre := serPreW }

end Computational.Proofs.WordRAM.Compile.CompileCodec2PWSz
