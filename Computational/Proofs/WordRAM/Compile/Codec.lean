/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.SpecG  -- proof-setup: allow-public-import

/-!
# Frame/register-parametric codec block contracts `SerFOK` / `DesFOK`

**Not trusted.**

One serializer contract and one deserializer contract that both the in-body `query` template
(`Comp.query`: serialize the query value from the heap, issue the `query` instruction, decode the
answer back onto the heap) and the phase prefix/suffix (`Phase.SerOK` / `Phase.DesOK`) consume.
Everything is parametric in the registers involved and in a set `Keep` of registers the block must
preserve, so one serializer / deserializer implementation (H7) can be instantiated for both uses.

* `SerFOK w M enc p o len hb src cur lenR Keep t tS Out`: from a configuration where `src`
  represents `v : t` in the heap window `[hb, hp)` and the cursor `cur` is at or above `hp`, the
  block writes words `ws` at the cursor and a bit length `n` into `lenR`, with `Out n ws v`
  (a loose word image, or the exact `packBits w (encode v)`; the `query` template states what it
  needs of `Out` as separate hypotheses). It advances the cursor past `ws` and keeps `hp` and every
  register in `Keep`. Time `tS v`.
* `DesFOK w M enc p o len hb inp inLen dstR Keep tD t In`: the input bits `bs` are laid out packed
  at `regs inp` with `regs inLen = |bs|` (the `query` instruction's answer layout, and `ramLoad`'s
  input layout from address `1`), the packed input lies below `hp`; for `In bs v` the block decodes
  `v` onto the heap: `dstR` represents `v` in `[hb, hp')`, `hp ≤ hp' ≤ hp + tD |bs|`, memory below the
  entry `hp` unchanged, registers in `Keep` kept. Time `tD |bs|`.

Corollaries: `SerFOK.toSerOK` (phase serializer: `src = regX`, `cur = regC`, `Keep ⊇ {fp, regOut,
regSt}`, `Out` lifted to word-padded bits) and `DesFOK.toDesOK` (phase deserializer: the
3-instruction prologue `desPrologue` (`regC := 1; regT := mem[0]`) then `DesFOK` with `inp = regC`,
`inLen = regT`, `dstR = regX`, `regSt ∈ Keep`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Codec

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits wordBits writeWords packBits)
open _root_.ReductionDsl (Sig Ty)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr)
open Computational.Proofs.WordRAM.Compile.SpecG (WordsAt)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT regOut regSt SerPre SerPost SerOK
  DesPre DesPost DesOK)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe straight_spec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (det_seq block_mono)
open OracleComp OracleSpec

variable {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-! ## Serializer -/

/-- Serializer entry: `src` represents `v` in `[hb, hp)`, the cursor `cur` is at or above `hp`, and
the `tS v` words above the cursor fit the word size. -/
@[expose] def SerFPre (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hb : Nat) (src cur : Fin numRegs)
    (tS : Nat) (t : Ty S) (v : t.denote) (c : RAMCfg numRegs) : Prop :=
  Repr w enc hb (c.data.regs regHp) c.data.mem t v (c.data.regs src) ∧
  c.data.regs regHp ≤ c.data.regs cur ∧ Fits w (c.data.regs cur + tS)

/-- Serializer exit: for some words `ws` (at most `tS`) with `Out n ws v`, where `n` is the final
value of `lenR`, `ws` was written at the cursor and nothing else in memory changed, and the cursor
advanced past it. `hp`, the query count and every register in `Keep` are unchanged. `Out` relates
the word image and the reported bit length to the value. Typical instances are the loose image
`t.LooseWordEnc w v ws ∧ n = ws.length * w`, or the exact `ws = packBits w (encode v) ∧
n = |encode v|`. -/
@[expose] def SerFPost (cur lenR : Fin numRegs) (Keep : Fin numRegs → Prop) (tS : Nat) {t : Ty S}
    (Out : Nat → List Nat → t.denote → Prop) (v : t.denote) (c c' : RAMCfg numRegs) : Prop :=
  ∃ ws : List Nat, Out (c'.data.regs lenR) ws v ∧ ws.length ≤ tS ∧
    c'.data.mem = writeWords c.data.mem (c.data.regs cur) ws ∧
    c'.data.regs cur = c.data.regs cur + ws.length ∧
    c'.data.regs regHp = c.data.regs regHp ∧ c'.queries = c.queries ∧
    ∀ i, Keep i → c'.data.regs i = c.data.regs i

/-- **Serializer block contract** (frame/register-parametric): deterministic, time `tS v`. -/
@[expose] def SerFOK (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len hb : Nat) (src cur lenR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (t : Ty S) (tS : t.denote → Nat)
    (Out : Nat → List Nat → t.denote → Prop) : Prop :=
  ∀ v : t.denote, ∃ g : RAMCfg numRegs → RAMCfg numRegs,
    BlockSpec (spec := spec) w M p o len (SerFPre w enc hb src cur (tS v) t v)
      (SerFPost cur lenR Keep (tS v) Out v) (tS v) (fun c => pure (some (g c)))

/-! ## Deserializer -/

/-- Deserializer entry: `regs inLen = |bs|`, the packed bits `packBits w bs` are at `regs inp`, the
packed input lies below `hp`, `0 < hb ≤ hp`, and `tD` words above `hp` fit the word size. -/
@[expose] def DesFPre (w hb : Nat) (inp inLen : Fin numRegs) (tD : Nat) (bs : List Bool)
    (c : RAMCfg numRegs) : Prop :=
  c.data.regs inLen = bs.length ∧ WordsAt c.data.mem (c.data.regs inp) (packBits w bs) ∧
  c.data.regs inp + (packBits w bs).length ≤ c.data.regs regHp ∧
  0 < hb ∧ hb ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + tD)

/-- Deserializer exit: `dstR` represents `v` in `[hb, hp')` with `hp ≤ hp' ≤ hp + tD`, memory below
the entry `hp` is unchanged, the query count and every register in `Keep` are unchanged. -/
@[expose] def DesFPost (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hb : Nat) (dstR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (tD : Nat) (t : Ty S) (v : t.denote) (c c' : RAMCfg numRegs) :
    Prop :=
  Repr w enc hb (c'.data.regs regHp) c'.data.mem t v (c'.data.regs dstR) ∧
  c.data.regs regHp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ c.data.regs regHp + tD ∧
  (∀ a, a < c.data.regs regHp → c'.data.mem a = c.data.mem a) ∧ c'.queries = c.queries ∧
  ∀ i, Keep i → c'.data.regs i = c.data.regs i

/-- **Deserializer block contract** (frame/register-parametric): for `In bs v`, deterministic,
time `tD |bs|`. -/
@[expose] def DesFOK (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len hb : Nat) (inp inLen dstR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (t : Ty S) (tD : Nat → Nat)
    (In : List Bool → t.denote → Prop) : Prop :=
  ∀ bs v, In bs v → ∃ g : RAMCfg numRegs → RAMCfg numRegs,
    BlockSpec (spec := spec) w M p o len (DesFPre w hb inp inLen (tD bs.length) bs)
      (DesFPost w enc hb dstR Keep (tD bs.length) t v) (tD bs.length) (fun c => pure (some (g c)))

/-! ## Phase serializer as a corollary -/

/-- The phase serializer contract follows from `SerFOK` with `src = regX`, `cur = regC`, `Keep`
containing `fp`, `regOut`, `regSt`, a uniform time bound `tS v ≤ T`, and the phase output relation
`fun bits v => ∃ n ws, Out n ws v ∧ bits = ws.flatMap (wordBits w)`. -/
theorem SerFOK.toSerOK {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len HB Hmax T : Nat} {lenR : Fin numRegs}
    {Keep : Fin numRegs → Prop} {t : Ty S} {tS : t.denote → Nat}
    {Out : Nat → List Nat → t.denote → Prop}
    (h : SerFOK (spec := spec) w M enc p o len HB regX regC lenR Keep t tS Out)
    (hfp : Keep regFp) (hout : Keep regOut) (hst : Keep regSt) (hT : ∀ v, 2 * tS v ≤ T) :
    SerOK (spec := spec) w M enc p o len HB Hmax T t
      (fun bits v => ∃ n ws, Out n ws v ∧ bits = ws.flatMap (wordBits w)) := by
  refine ⟨T / 2, T / 2, by omega, fun v => ?_⟩
  obtain ⟨g, hg⟩ := h v
  have hvT : tS v ≤ T / 2 := by have := hT v; omega
  refine ⟨g, hg.mono ?_ ?_ hvT⟩
  · rintro c ⟨hpc, hR, hC, -, hle, hF⟩
    refine ⟨hpc, hR, by omega, ?_⟩
    exact Phase.fits_mono (by omega) hF
  · rintro c c' - ⟨hpc', ws, hO, hlen, hmem, hcur, hhp, -, hK⟩
    exact ⟨hpc', ws, ⟨_, ws, hO, rfl⟩, by omega, hmem, hcur, hhp,
      hK _ hfp, hK _ hout, hK _ hst⟩

/-! ## Phase deserializer as a corollary -/

/-- Phase deserializer prologue: point `regC` at the packed input (address `1`) and load its bit
length `mem[0]` into `regT`. -/
@[expose] def desPrologue : List (RAMInstr numRegs) := [.const regC 1, .const regT 0, .load regT regT]

theorem desPrologue_exec (c : RAMCfg numRegs) :
    (execs desPrologue c).data.regs regC = 1 ∧ (execs desPrologue c).data.regs regT = c.data.mem 0 ∧
    (execs desPrologue c).data.regs regHp = c.data.regs regHp ∧
    (execs desPrologue c).data.regs regSt = c.data.regs regSt ∧
    (execs desPrologue c).data.mem = c.data.mem := by
  simp [desPrologue, exec, MainSecurity.RAMData.set, Function.update, regC, regT, regHp, regSt]

/-- The phase deserializer contract follows from the prologue `desPrologue` followed by a `DesFOK`
block with `inp = regC`, `inLen = regT`, `dstR = regX`, `regSt ∈ Keep`, and `tD n ≤ T` on the
admissible inputs; the phase time is `3 + T`. -/
theorem DesFOK.toDesOK {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len HB T : Nat} {Keep : Fin numRegs → Prop} {t : Ty S}
    {tD : Nat → Nat} {In : List Bool → t.denote → Prop}
    (hpro : Computational.Proofs.WordRAM.RamLib.Spec.BlockAt p o desPrologue)
    (h : DesFOK (spec := spec) w M enc p (o + 3) len HB regC regT regX Keep t tD In)
    (hst : Keep regSt) (hT : ∀ bs v, In bs v → tD bs.length ≤ T) :
    DesOK (spec := spec) w M enc p o (3 + len) HB (3 + T) t In := by
  intro bs v hin
  obtain ⟨g, hg⟩ := h bs v hin
  have hTb := hT bs v hin
  have hA := block_mono (straight_spec (spec := spec) w M p desPrologue o hpro)
    (Pre' := DesPre w HB (3 + T) bs)
    (Post' := fun c c' => c' = execs desPrologue c ∧ DesPre w HB (3 + T) bs c)
    (fun c _ hc => by
      have h1 : Fits w 1 :=
        Phase.fits_mono (show 1 ≤ c.data.regs regHp + (3 + T) by omega) hc.2.2.2.2
      simp [desPrologue, SafeAll, Safe, Phase.fits_mono (Nat.zero_le 1) h1, h1])
    (fun c c' _ hc _ h' => ⟨h', hc⟩) le_rfl
  refine ⟨_, block_mono (det_seq hA hg ?_) (fun _ _ h => h) ?_ (Nat.add_le_add_left hTb 3)⟩
  · rintro c - - - ⟨-, hm, hpk, h0, hHB, hF⟩
    obtain ⟨hC, hTr, hHp, -, hmem⟩ := desPrologue_exec c
    refine ⟨?_, ?_, ?_, h0, by omega, Phase.fits_mono (by omega) hF⟩
    · rw [hTr, hm 0 (by omega)]; rfl
    · intro k hk
      rw [hmem, hC, Nat.add_comm, hm (k + 1) (by omega)]
      simp [List.getElem?_eq_getElem hk]
    · rw [hC, hHp]; omega
  · rintro c c'' - - - ⟨⟨-, -⟩, rfl, hR, hle, hle', hbelow, -, hK⟩
    obtain ⟨-, -, hHp, hSt, hmem⟩ := desPrologue_exec c
    refine ⟨hR, by omega, by omega, fun a ha => ?_, by rw [hK _ hst, hSt]⟩
    rw [hbelow a (by omega), hmem]

end Computational.Proofs.WordRAM.Compile.Codec
