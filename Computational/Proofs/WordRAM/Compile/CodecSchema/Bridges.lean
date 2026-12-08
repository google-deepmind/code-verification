/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodecSchema.Sound  -- proof-setup: allow-public-import CodecBundle, DesFOKNT, DesOKT, SerFOKT, SerOKT, NSerIT appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Touched.MacroWord  -- proof-setup: allow-public-import Canonical Touched.MacroWord.DesOKT, SerFOKT, SerOKT, SerOKPT appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Touched.Native  -- proof-setup: allow-public-import Canonical Touched.Native.DesFOKNT and Touched.Native.NSerIT appear in public signatures

/-!
# Canonical `Touched.Native` & `Touched.MacroWord` Bridges for `CodecSchema` (`CodecSchema/Bridges`)

**Not trusted.** Thin zero-duplication adapter strictly layered above `CodecSchema.Sound`,
`Compile.Touched.Native`, and `Compile.Touched.MacroWord` — zero upward imports of `Templates/*`,
`Session/*`, `Form1/*`, or `CompQuerySer`.

Because `CodecSchema.Leaves` imports `Compile.Touched.Basic` directly, every `CodecSchema`
contract already shares the exact canonical `TouchedBelow` / `BlockTouched` / `BlockExitsTouched`
types. This module provides 1-line drop-in bridges into the exact canonical sidecar predicates:

* `Computational.Proofs.WordRAM.Compile.Touched.Native.DesFOKNT`
* `Computational.Proofs.WordRAM.Compile.Touched.Native.NSerIT`
* `Computational.Proofs.WordRAM.Compile.Touched.MacroWord.DesOKT`
* `Computational.Proofs.WordRAM.Compile.Touched.MacroWord.SerFOKT`
* `Computational.Proofs.WordRAM.Compile.Touched.MacroWord.SerOKT` / `SerOKPT`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodecSchema.Bridges

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram packBits)
open _root_.ReductionDsl (Sig Ty)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp ValFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regLen)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rONE rZ rWR rC)
open Computational.Proofs.WordRAM.Native.DesI (NScratch)
open Computational.Proofs.WordRAM.Native.DesFOKN (NwRegs)
open Computational.Proofs.WordRAM.Native.SerI (SerKeepN)
open Computational.Proofs.WordRAM.Compile.CodecSchema.Schema (BaseCodec WireSchema
  compileDesCode compileDesPhaseCode compileSerBlock)
open Computational.Proofs.WordRAM.Compile.CodecSchema.SerSound (NSerIT SerFOKT SerOKT)
open Computational.Proofs.WordRAM.Compile.CodecSchema.Sound (DesFOKNT DesOKT CodecBundle)

section DirectBridges

variable {S : Sig} {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- Direct 1-line bridge from `CodecSchema.Sound.DesFOKNT` to canonical
`Touched.Native.DesFOKNT`. -/
theorem desFOKNT_toTouchedNative {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {o len hb : Nat}
    {inp off inLen dstR : Fin numRegs} {Keep : Fin numRegs → Prop} {t : Ty S} {tD : Nat → Nat}
    {In : List Bool → t.denote → Prop}
    (h : DesFOKNT (spec := spec) w M enc p o len hb inp off inLen dstR Keep t tD In) :
    Computational.Proofs.WordRAM.Compile.Touched.Native.DesFOKNT (spec := spec) w M enc p o len hb
      inp off inLen dstR Keep t tD In :=
  ⟨h.1, fun pre bs v hv => h.blockTouched pre bs v hv⟩

/-- Direct 1-line bridge from `CodecSchema.SerSound.NSerIT` to canonical
`Touched.Native.NSerIT`. -/
theorem nserIT_toTouchedNative {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (S0 : NSerIT w enc lenR t π) :
    Computational.Proofs.WordRAM.Compile.Touched.Native.NSerIT S0.base :=
  fun M p o hb H R v acc hc => S0.blockTouched M p o hb H R v acc hc

/-- Direct 1-line bridge from `CodecSchema.Sound.DesOKT` to canonical
`Touched.MacroWord.DesOKT`. -/
theorem desOKT_toTouchedMacroWord {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {o len HB tD : Nat}
    {t : Ty S} {In : List Bool → t.denote → Prop}
    (h : DesOKT (spec := spec) w M enc p o len HB tD t In) :
    Computational.Proofs.WordRAM.Compile.Touched.MacroWord.DesOKT (spec := spec) w M enc p o len
      HB tD t In :=
  ⟨h.1, fun bs v hv => h.blockTouched bs v hv⟩

/-- Direct 1-line bridge from `CodecSchema.SerSound.SerFOKT` to canonical
`Touched.MacroWord.SerFOKT`. -/
theorem serFOKT_toTouchedMacroWord {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {o len hb : Nat}
    {src cur lenR : Fin numRegs} {Keep : Fin numRegs → Prop} {t : Ty S} {tS : t.denote → Nat}
    {Out : Nat → List Nat → t.denote → Prop}
    (h : SerFOKT (spec := spec) w M enc p o len hb src cur lenR Keep t tS Out) :
    Computational.Proofs.WordRAM.Compile.Touched.MacroWord.SerFOKT (spec := spec) w M enc p o len
      hb src cur lenR Keep t tS Out :=
  ⟨h.1, fun v => h.blockTouched v⟩

/-- Direct 1-line bridge from `CodecSchema.SerSound.SerOKT` to canonical
`Touched.MacroWord.SerOKT`. -/
theorem serOKT_toTouchedMacroWord {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {o len HB Hmax tS : Nat}
    {t : Ty S} {Out : List Bool → t.denote → Prop}
    (h : SerOKT (spec := spec) w M enc p o len HB Hmax tS t Out) :
    Computational.Proofs.WordRAM.Compile.Touched.MacroWord.SerOKT (spec := spec) w M enc p o len
      HB Hmax tS t Out :=
  ⟨h.1, fun v => h.blockTouched v⟩

/-- Direct 1-line bridge from `CodecSchema.SerSound.SerOKT` to canonical
`Touched.MacroWord.SerOKPT` for any guard predicate `P`. -/
theorem serOKT_toTouchedMacroWord_serOKPT {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {o len HB Hmax tS : Nat}
    {t : Ty S} {P : t.denote → Prop} {Out : List Bool → t.denote → Prop}
    (h : SerOKT (spec := spec) w M enc p o len HB Hmax tS t Out) :
    Computational.Proofs.WordRAM.Compile.Touched.MacroWord.SerOKPT (spec := spec) w M enc p o len
      HB Hmax tS t P Out :=
  (serOKT_toTouchedMacroWord h).toSerOKPT

end DirectBridges

section BundleBridges

variable {S : Sig} {bc : BaseCodec S} {w : Nat} {t : Ty S} {s : WireSchema S t}
  {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- Drop-in `CodecBundle` → canonical `Touched.Native.DesFOKNT` (ALL 11 constructors). -/
theorem bundle_des_toTouchedNative (B : CodecBundle bc w s) (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb N : Nat) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop)
    (In : List Bool → t.denote → Prop) (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hwN : w ≤ N) (hmax : s.desMaxK ≤ N) (hoN : o + s.desCodeLen ≤ N)
    (hIn : ∀ bs v, In bs v → bs = s.encode bc.enc v ∧ s.Valid bc.enc v ∧ ValFitsW w bc.enc t v)
    (hc : BlockAt p o (compileDesCode w bc.enc B.hw s B.hW inp off dstR o)) :
    Computational.Proofs.WordRAM.Compile.Touched.Native.DesFOKNT (spec := spec) w M bc.enc p o
      s.desCodeLen hb inp off inLen dstR Keep t (s.desTD w) In :=
  desFOKNT_toTouchedNative
    (B.des_sound (spec := spec) M p o hb N inp off inLen dstR Keep In hr hdH hKeep hwN hmax hoN
      hIn hc).2.2.2.2.1

/-- Drop-in `CodecBundle` → canonical `Touched.Native.DesFOKNT` with tight `s.desSlopeTD w`
(`s.noList = true`). -/
theorem bundle_des_noList_toTouchedNative (B : CodecBundle bc w s) (hNL : s.noList = true)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb N : Nat)
    (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop)
    (In : List Bool → t.denote → Prop) (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hwN : w ≤ N) (hmax : s.desMaxK ≤ N) (hoN : o + s.desCodeLen ≤ N)
    (hIn : ∀ bs v, In bs v → bs = s.encode bc.enc v ∧ s.Valid bc.enc v ∧ ValFitsW w bc.enc t v)
    (hc : BlockAt p o (compileDesCode w bc.enc B.hw s B.hW inp off dstR o)) :
    Computational.Proofs.WordRAM.Compile.Touched.Native.DesFOKNT (spec := spec) w M bc.enc p o
      s.desCodeLen hb inp off inLen dstR Keep t (s.desSlopeTD w) In :=
  desFOKNT_toTouchedNative
    (B.des_sound_noList (spec := spec) hNL M p o hb N inp off inLen dstR Keep In hr hdH hKeep hwN
      hmax hoN hIn hc).2.2.2.2.1

/-- Drop-in `CodecBundle` → canonical `Touched.Native.NSerIT` (`s.noList = true`). -/
theorem bundle_toTouchedNativeNSerIT (B : CodecBundle bc w s) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (hNL : s.noList = true) (hV : ∀ v, s.Valid bc.enc v) (π : List Bool) :
    Computational.Proofs.WordRAM.Compile.Touched.Native.NSerIT (B.toNSerIT h13 hNL hV π).base :=
  nserIT_toTouchedNative (B.toNSerIT h13 hNL hV π)

/-- Drop-in `CodecBundle` → canonical `Touched.MacroWord.DesOKT` (ALL 11 constructors). -/
theorem bundle_desPhase_toTouchedMacroWord (B : CodecBundle bc w s) (M : RAMMacros)
    (p : RAMProgram numRegs) (o HB T N : Nat) (In : List Bool → t.denote → Prop)
    (hwN : w ≤ N) (hmax : s.desMaxK ≤ N) (hoN : o + s.desPhaseLen ≤ N)
    (hIn : ∀ bs v, In bs v → bs = s.encode bc.enc v ∧ s.Valid bc.enc v ∧ ValFitsW w bc.enc t v ∧
      s.desTD w bs.length ≤ T)
    (hc : BlockAt p o (compileDesPhaseCode w bc.enc B.hw s B.hW o)) :
    Computational.Proofs.WordRAM.Compile.Touched.MacroWord.DesOKT (spec := spec) w M bc.enc p o
      s.desPhaseLen HB (4 + T) t In :=
  desOKT_toTouchedMacroWord
    (B.desPhase_sound (spec := spec) M p o HB T N In hwN hmax hoN hIn hc).2.2.2.1

/-- Drop-in `CodecBundle` → canonical `Touched.MacroWord.DesOKT` with tight `s.desSlopeTD w`
(`s.noList = true`). -/
theorem bundle_desPhase_noList_toTouchedMacroWord (B : CodecBundle bc w s) (hNL : s.noList = true)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB T N : Nat) (In : List Bool → t.denote → Prop)
    (hwN : w ≤ N) (hmax : s.desMaxK ≤ N) (hoN : o + s.desPhaseLen ≤ N)
    (hIn : ∀ bs v, In bs v → bs = s.encode bc.enc v ∧ s.Valid bc.enc v ∧ ValFitsW w bc.enc t v ∧
      s.desSlopeTD w bs.length ≤ T)
    (hc : BlockAt p o (compileDesPhaseCode w bc.enc B.hw s B.hW o)) :
    Computational.Proofs.WordRAM.Compile.Touched.MacroWord.DesOKT (spec := spec) w M bc.enc p o
      s.desPhaseLen HB (4 + T) t In :=
  desOKT_toTouchedMacroWord
    (B.desPhase_sound_noList (spec := spec) hNL M p o HB T N In hwN hmax hoN hIn hc).2.2.2.1

/-- Drop-in `CodecBundle` → canonical `Touched.MacroWord.SerFOKT` (`s.noList = true`). -/
theorem bundle_serFOKT_toTouchedMacroWord (B : CodecBundle bc w s) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (hNL : s.noList = true) (hV : ∀ v, s.Valid bc.enc v)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat) (src : Fin numRegs)
    {Keep : Fin numRegs → Prop} (hKeep : ∀ i, Keep i → SerKeepN lenR i)
    (hc : BlockAt p o (compileSerBlock w src lenR s o)) :
    Computational.Proofs.WordRAM.Compile.Touched.MacroWord.SerFOKT (spec := spec) w M bc.enc p o
      s.serBlockLen hb src regC lenR Keep t (fun v => s.serTD (s.encode bc.enc v).length)
      (fun n ws v => ws = packBits w (s.encode bc.enc v) ∧ n = (s.encode bc.enc v).length) :=
  serFOKT_toTouchedMacroWord (B.ser_serFOKT (spec := spec) h13 hNL hV M p o hb src hKeep hc)

/-- Drop-in `CodecBundle` → canonical `Touched.MacroWord.SerOKT` (`s.noList = true`). -/
theorem bundle_serOKT_toTouchedMacroWord (B : CodecBundle bc w s) (hNL : s.noList = true)
    (hV : ∀ v, s.Valid bc.enc v) (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax tS : Nat)
    (htS : ∀ v : t.denote, 2 * s.serTD (s.encode bc.enc v).length ≤ tS)
    (hc : BlockAt p o (compileSerBlock w regX regLen s o)) :
    Computational.Proofs.WordRAM.Compile.Touched.MacroWord.SerOKT (spec := spec) w M bc.enc p o
      s.serBlockLen HB Hmax tS t
      (fun bs v => ∃ k, k < w ∧ bs = s.encode bc.enc v ++ List.replicate k false ∧
        s.decode bc.dec bs = some (v, List.replicate k false)) :=
  serOKT_toTouchedMacroWord (B.ser_serOKT (spec := spec) hNL hV M p o HB Hmax tS htS hc)

/-- Drop-in `CodecBundle` → canonical `Touched.MacroWord.SerOKPT` (`s.noList = true`). -/
theorem bundle_serOKPT_toTouchedMacroWord (B : CodecBundle bc w s) (hNL : s.noList = true)
    (hV : ∀ v, s.Valid bc.enc v) (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax tS : Nat)
    (P : t.denote → Prop) (htS : ∀ v : t.denote, 2 * s.serTD (s.encode bc.enc v).length ≤ tS)
    (hc : BlockAt p o (compileSerBlock w regX regLen s o)) :
    Computational.Proofs.WordRAM.Compile.Touched.MacroWord.SerOKPT (spec := spec) w M bc.enc p o
      s.serBlockLen HB Hmax tS t P
      (fun bs v => ∃ k, k < w ∧ bs = s.encode bc.enc v ++ List.replicate k false ∧
        s.decode bc.dec bs = some (v, List.replicate k false)) :=
  serOKT_toTouchedMacroWord_serOKPT (B.ser_serOKT (spec := spec) hNL hV M p o HB Hmax tS htS hc)

end BundleBridges

end Computational.Proofs.WordRAM.Compile.CodecSchema.Bridges
