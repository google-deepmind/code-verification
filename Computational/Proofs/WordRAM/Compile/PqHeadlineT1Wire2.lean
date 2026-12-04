/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire  -- proof-setup: allow-public-import

/-!
# Two-stage T1 at a fixed word wire spec (`PqHeadlineT1Wire2`)

**Not trusted.** The two-stage half of `PqHeadlineT1Wire`: fixes the boundary wire spec of
`T1TwoTV` to `pqWire2` (every boundary codec `Ty.wordCodec w` with a free default, game codec
`wordGame`, both bridges the interface's own), the query guard to `pqQin w Cd`, the stage-2 input
guard to `pqYin w rIn2` (`rIn2.Fits w`), and `HB`/`FB`/`dst` to `pqHB`/`pqFB`/`pqDst`; discharges
`des*` / `ser*` / `lay*` / `hdst` of `PqResid2` at `pqCodec`. What remains is `PqResid2W`.
-/
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1 (FitsL)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Codec (DesTy)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire (ifaceBridge pqHB wordGame wordWire)
open MainSecurity (BitCodec RAMMacros TwoStageWireSpec wordBits)
open ReductionDsl (Comp GameCodec Iface Ops Sig TwoStageCostedReduction Ty pqAtomicOps pqAtomicSig)

public section

namespace Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire2

set_option autoImplicit false

open OracleSpec
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval AnsPred gsupp ValFitsW)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compileComp)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (WidthOK InOK)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseProg PhaseCode)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode blockAt_whole)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (Inv1N Inv2N InvPN)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (ReachOK2QY)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWordCodecIface (OutWord)
open Computational.Proofs.WordRAM.Compile.PqSingleStage (pqLawful)

/-! ## 7. Two-stage wire spec, stage-2 guard, small facts -/

section Wire2

variable {ι : Type} {T : OracleSpec ι} {κ : Type} {G : OracleSpec κ}

/-- **The fixed two-stage wire spec.** -/
abbrev pqWire2 (w : Nat) (I : Iface pqAtomicSig T) (Cd : GameCodec pqAtomicSig G)
    {rIn ch rIn2 aIn aOut out : Ty pqAtomicSig} (dIn : rIn.denote) (dCh : ch.denote)
    (dIn2 : rIn2.denote) (dAIn : aIn.denote) (dAOut : aOut.denote) (dOut : out.denote)
    (dR : Cd.R.denote) :
    TwoStageWireSpec G (fun q : (Σ g : I.Tag, (I.dom g).denote) => (I.cod q.1).denote)
      (fun q : (Σ g : I.Tag, (I.dom g).denote) => (I.cod q.1).denote) T rIn.denote ch.denote
      rIn2.denote aIn.denote aOut.denote out.denote :=
  ⟨wordWire w rIn dIn, wordWire w ch dCh, wordWire w rIn2 dIn2, wordWire w aIn dAIn,
    wordWire w aOut dAOut, wordWire w out dOut, wordGame w Cd dR, ifaceBridge I, ifaceBridge I⟩

/-- **The fixed stage-2 input guard**: the input fits `w` (`Ty.Fits`). -/
abbrev pqYin (w : Nat) (t : Ty pqAtomicSig) (y : t.denote) : Prop := t.Fits w y

/-- The `des` input facts for any `w`-fitting value of a `DesTy` type. -/
theorem fits_inQ {w B : Nat} (hw : 64 ≤ w) (hw' : w ≤ 192) (hwB : w ≤ B)
    {t : Ty pqAtomicSig} (ht : DesTy t) (v : t.denote) (h : t.Fits w v) :
    ValFitsW w sEnc t v ∧ t.Fits B v ∧
      InOK w pqHB (@MainSecurity.BitCodec.encode _ (t.wordCodec w) v) :=
  PqHeadlineT1Wire.fits_inQ hw hw' hwB ht v h

/-- The word codec of a pair is the concatenation. -/
theorem wordCodec_prod (w : Nat) (t u : Ty pqAtomicSig) (a : t.denote) (b : u.denote) :
    @MainSecurity.BitCodec.encode _ ((ReductionDsl.Ty.prod t u).wordCodec w) (a, b) =
      @MainSecurity.BitCodec.encode _ (t.wordCodec w) a ++ @MainSecurity.BitCodec.encode _ (u.wordCodec w) b := by
  change ((t.wordEnc (max w 1) a ++ u.wordEnc (max w 1) b).flatMap (wordBits (max w 1))) =
    (t.wordEnc (max w 1) a).flatMap (wordBits (max w 1)) ++
      (u.wordEnc (max w 1) b).flatMap (wordBits (max w 1))
  exact List.flatMap_append

/-- Prefix decoding of a loose word image followed by arbitrary trailing bits. -/
theorem decodeOut_loose_append {w : Nat} (hw : 0 < w) {t : Ty pqAtomicSig} (hno : t.NoTbl)
    (d : t.denote) {ws : List Nat} {v : t.denote} (hl : t.LooseWordEnc w v ws)
    (hvf : ValFitsW w sEnc t v) (rest : List Bool) :
    (wordWire w t d).decodeOut (ws.flatMap (wordBits w) ++ rest) = v := by
  have hd := Computational.Proofs.WordRAM.DslWordCodecProofs.wordDec_loose pqLawful hw t hno v ws
    rest (Computational.Proofs.WordRAM.DslWordCodecProofs.wFits_of_valFitsW hw t v hvf) hl
  have hmax : max w 1 = w := Nat.max_eq_left hw
  have hd' : @MainSecurity.BitCodec.decode _ (t.wordCodec w) (ws.flatMap (wordBits w) ++ rest) =
      some (v, rest) := by
    change t.wordDec (max w 1) _ = _
    rw [hmax]; exact hd
  simp [MainSecurity.WireCodec.decodeOut, hd']

end Wire2

/-! ## 8. Block extractors for the six two-stage phases -/

section Blocks2

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem blk_pre (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I) (pc : PhaseCode)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    BlockAt (compilePhase w E EC pc cm) 0 pc.pre := by
  have h := blockAt_whole (compilePhase w E EC pc cm)
  simp only [compilePhase, phaseProg] at h ⊢
  exact h.left.left

theorem blk_suf (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I) (pc : PhaseCode)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) {lB : Nat}
    (hl : ∀ offs dst o, (compileComp w E EC cm offs dst o).length = lB) :
    BlockAt (compilePhase w E EC pc cm) (pc.pre.length + lB) pc.suf := by
  have h := blockAt_whole (compilePhase w E EC pc cm)
  simp only [compilePhase, phaseProg] at h ⊢
  have h2 := h.right.left
  simpa [List.length_append, hl] using h2

end Blocks2

/-! ## 9. Two-stage reduced residuals -/

section Resid2W

/-- The `.sum` serializer image splits into the tag word and the payload image. -/
theorem outWord_sum_inl {w : Nat} (hw : 0 < w) {t u : Ty pqAtomicSig} (hno : t.NoTbl)
    (d : t.denote) {bs : List Bool} {a : t.denote}
    (h : OutWord w (.sum t u) bs (.inl a) ∧ ValFitsW w sEnc (.sum t u) (.inl a)) :
    ∃ resp, bs = wordBits w 0 ++ resp ∧
      (wordWire w t d).decodeOut (resp ++ List.replicate (w - 1) false) = a := by
  obtain ⟨⟨ws, rfl, ws', rfl, hl⟩, hv⟩ := h
  exact ⟨ws'.flatMap (wordBits w), List.flatMap_cons .., decodeOut_loose_append hw hno d hl hv _⟩

theorem outWord_sum_inr {w : Nat} (hw : 0 < w) {t u : Ty pqAtomicSig} (hno : u.NoTbl)
    (d : u.denote) {bs : List Bool} {a : u.denote}
    (h : OutWord w (.sum t u) bs (.inr a) ∧ ValFitsW w sEnc (.sum t u) (.inr a)) :
    ∃ resp, bs = wordBits w 1 ++ resp ∧
      (wordWire w u d).decodeOut (resp ++ List.replicate (w - 1) false) = a := by
  obtain ⟨⟨ws, rfl, ws', rfl, hl⟩, hv⟩ := h
  exact ⟨ws'.flatMap (wordBits w), List.flatMap_cons .., decodeOut_loose_append hw hno d hl hv _⟩

end Resid2W

end Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire2
