/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqHeadlineT1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqCodecFits  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.PqxdhIoFacts
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBounds
import Computational.Proofs.WordRAM.Compile.PqQueriesInKeyInd

/-!
# T1 with the concrete codec (`PqHeadlineT1Codec`)

**Not trusted.** Boolean codec type checkers (`DesTy`/`SerTy`, `CodecTys1`/`CodecTys2`), concrete
PQXDH codec (`pqCodec`, `pqW`, `pqL`, `pqCCq`, `pqCC0q`), its `DesOK`/`SerOKP` phase contracts,
and `t1_sig_pq`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqHeadlineT1Codec

open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram TransducerWireSpec)
open _root_.ReductionDsl (CostedReduction GameCodec Iface TwoStageCostedReduction Ty
  atomicBaseSamplers pqAtomicOps pqAtomicSig timeBudget wordAnsCodec wordSigmaCodec)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (shcrKeyInd1KeyKindAtomicProg sigKeyInd1KeyKindAtomicProg)
open Computational.Proofs.SignalPqxdh.PqxdhIoFacts (ioHonest_keyInd_sigAndDdh)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms
  (aeadCpa1KeyKindProg shcrAuth1KeyKindProg)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (SerOKP)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (fsWordA)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW numRegs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWordCodecIface (InWord OutWord)
open Computational.Proofs.WordRAM.Compile.MacroWordListCodec (tyLF)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK)
open Computational.Proofs.WordRAM.Compile.PqBlobOps (opBlobB)
open Computational.Proofs.WordRAM.Compile.PqCodecFits (listPhaseCodec listPhaseCodec_desOK_fits
  listPhaseCodec_fuel listPhaseCodec_serOKP_fits pqCC0_num pqCC_num pqK_le pqK_le_ser pqTD pqTS
  tyAllBase_of_tyKOk tyKOk)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1 (FitsL PqResid1 pqProg1 pqSw t1_single_tv
  wireAnsOfCod)
open Computational.Proofs.WordRAM.Compile.PqIteNatSafe (pqAnyB pqLenB)
open Computational.Proofs.WordRAM.Compile.PqQueriesInKeyInd (sig_red)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode pqSigAndDdhIface_shape pqSigAndDdhTC)
open Computational.Proofs.WordRAM.Compile.PqSingleStage (pqE pqEC pqM)
open Computational.Proofs.WordRAM.DslBitCodecProofs (SortLenLe tyAllBase tyFlat tyFlat_noTbl tyNodes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)

/-! ## 1. Boolean type checkers -/

@[expose] def flB : Ty pqAtomicSig → Bool
  | .base _ | .unit | .bool | .nat => true
  | .opt t => flB t
  | .prod t u | .sum t u => flB t && flB u
  | .list _ | .tbl _ => false

@[expose] def lfB : Ty pqAtomicSig → Bool
  | .base _ | .unit | .bool | .nat => true
  | .opt t => lfB t
  | .prod t u | .sum t u => lfB t && lfB u
  | .list t => flB t
  | .tbl _ => false

theorem flB_sound : ∀ t : Ty pqAtomicSig, flB t = true → tyFlat t
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => trivial
  | .opt t, h => flB_sound t h
  | .prod t u, h | .sum t u, h => by
      simp only [flB, Bool.and_eq_true] at h; exact ⟨flB_sound t h.1, flB_sound u h.2⟩
  | .list _, h | .tbl _, h => by simp [flB] at h

theorem lfB_sound : ∀ t : Ty pqAtomicSig, lfB t = true → tyLF t
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => trivial
  | .opt t, h => lfB_sound t h
  | .prod t u, h | .sum t u, h => by
      simp only [lfB, Bool.and_eq_true] at h; exact ⟨lfB_sound t h.1, lfB_sound u h.2⟩
  | .list t, h => flB_sound t h
  | .tbl _, h => by simp [lfB] at h

structure DesTy (t : Ty pqAtomicSig) : Prop where
  flat : tyFlat t
  lenK : tyAllBase (SortLenLe 73730) t
  nodes : tyNodes t ≤ 147

structure SerTy (t : Ty pqAtomicSig) : Prop where
  lf : tyLF t
  lenK : tyAllBase (SortLenLe 74864) t
  nodes : tyNodes t ≤ 120

@[expose] def desB (t : Ty pqAtomicSig) : Bool := flB t && tyKOk 73730 t && decide (tyNodes t ≤ 147)
@[expose] def serB (t : Ty pqAtomicSig) : Bool := lfB t && tyKOk 74864 t && decide (tyNodes t ≤ 120)

theorem desB_sound {t : Ty pqAtomicSig} (h : desB t = true) : DesTy t := by
  simp only [desB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨flB_sound t h.1.1, tyAllBase_of_tyKOk t h.1.2, h.2⟩

theorem serB_sound {t : Ty pqAtomicSig} (h : serB t = true) : SerTy t := by
  simp only [serB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨lfB_sound t h.1.1, tyAllBase_of_tyKOk t h.1.2, h.2⟩

/-! ## 2. Per-reduction codec type bundles -/

section Tys

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {κ : Type}
  {G : OracleSpec κ} {C : GameCodec pqAtomicSig G}

@[expose] def CodecTys1 {rIn aIn aOut out : Ty pqAtomicSig}
    (_R : CostedReduction pqAtomicOps I G C rIn aIn aOut out) : Prop :=
  DesTy rIn ∧ DesTy C.Q ∧ DesTy aOut ∧ SerTy aIn ∧ SerTy C.R ∧ SerTy out

@[expose] def CodecTys2 {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (_R : TwoStageCostedReduction pqAtomicOps I G C rIn aIn aOut ch rIn2 out) : Prop :=
  DesTy rIn ∧ DesTy C.Q ∧ DesTy aOut ∧ DesTy rIn2 ∧ DesTy (.prod aOut rIn2) ∧
    SerTy aIn ∧ SerTy C.R ∧ SerTy out ∧ SerTy ch ∧ SerTy (.sum C.R ch)

@[expose] def chk1 {rIn aIn aOut out : Ty pqAtomicSig}
    (_R : CostedReduction pqAtomicOps I G C rIn aIn aOut out) : Bool :=
  desB rIn && desB C.Q && desB aOut && serB aIn && serB C.R && serB out

@[expose] def chk2 {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (_R : TwoStageCostedReduction pqAtomicOps I G C rIn aIn aOut ch rIn2 out) : Bool :=
  desB rIn && desB C.Q && desB aOut && desB rIn2 && desB (.prod aOut rIn2) &&
    serB aIn && serB C.R && serB out && serB ch && serB (.sum C.R ch)

theorem codecTys1_of {rIn aIn aOut out : Ty pqAtomicSig}
    {R : CostedReduction pqAtomicOps I G C rIn aIn aOut out} (h : chk1 R = true) :
    CodecTys1 R := by
  simp only [chk1, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨desB_sound h1, desB_sound h2, desB_sound h3, serB_sound h4, serB_sound h5, serB_sound h6⟩

theorem codecTys2_of {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {R : TwoStageCostedReduction pqAtomicOps I G C rIn aIn aOut ch rIn2 out}
    (h : chk2 R = true) : CodecTys2 R := by
  simp only [chk2, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨desB_sound h1, desB_sound h2, desB_sound h3, desB_sound h4, desB_sound h5,
    serB_sound h6, serB_sound h7, serB_sound h8, serB_sound h9, serB_sound h10⟩

end Tys

abbrev Sref : SignalPqxdh.Setup := SignalPqxdh.deploymentSetup
abbrev bref : SignalPqxdh.QueryBudget := ⟨1, 1, 1, 1⟩

theorem chk_sig : chk1 (sigKeyInd1KeyKindAtomicProg Sref bref) = true := by decide +kernel
theorem chk_shcrK : chk2 (shcrKeyInd1KeyKindAtomicProg Sref bref) = true := by decide +kernel
theorem chk_shcrA : chk2 (shcrAuth1KeyKindProg Sref bref) = true := by decide +kernel
theorem chk_cpa : chk2 (aeadCpa1KeyKindProg Sref bref) = true := by decide +kernel

/-! ## 3. Concrete codec, contracts, and `t1_sig_pq` -/

abbrev pqW (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) (B_A : Nat) : Nat :=
  2 * (SignalPqxdh.Security.stepCostBudget S b + b.q_total + 1) * (B_A + 1)

abbrev pqL (b : SignalPqxdh.QueryBudget) : Nat := 2 * b.q_total + 2

abbrev pqCodec (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) (w B_A : Nat) :
    CodecCode pqAtomicSig :=
  listPhaseCodec w (pqTD 147 1153 (2 * pqW S b B_A)) (pqTS 120 1170 (pqL b) (2 * pqW S b B_A))

abbrev pqCCq (b : SignalPqxdh.QueryBudget) : Nat := 1186437 + 1965600 * (1 + pqL b)
abbrev pqCC0q (b : SignalPqxdh.QueryBudget) : Nat := 47351 + 62880 * (1 + pqL b)

section Contracts

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)]

theorem serOKP_mono {w : Nat} {M : RAMMacros}
    {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {p : RAMProgram numRegs} {o len HB Hmax tS : Nat} {t : Ty pqAtomicSig}
    {P P' : t.denote → Prop} {Out : List Bool → t.denote → Prop} (hP : ∀ v, P' v → P v)
    (h : SerOKP (spec := spec) w M enc p o len HB Hmax tS t P Out) :
    SerOKP (spec := spec) w M enc p o len HB Hmax tS t P' Out :=
  let ⟨a, c, h1, h2⟩ := h; ⟨a, c, h1, fun v hv => h2 v (hP v hv)⟩

theorem pqCodec_serOKP (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) {w B_A Wb : Nat}
    (hw : 64 ≤ w) (hWb : Wb ≤ 2 * pqW S b B_A) {t : Ty pqAtomicSig} (ht : SerTy t)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : Nat)
    (hblk : BlockAt p o ((pqCodec S b w B_A).ser t o)) :
    SerOKP (spec := spec) w M sEnc p o ((pqCodec S b w B_A).serLen t) HB Hmax
      (pqCodec S b w B_A).tS t (FitsL Wb (pqL b) t)
      (fun bs v => OutWord w t bs v ∧ ValFitsW w sEnc t v) :=
  serOKP_mono (fun v hv => ⟨hv.2, ReductionDsl.Ty.fits_mono hWb _ _ hv.1⟩)
    (listPhaseCodec_serOKP_fits (by omega) (pqK_le_ser hw) ht.lf ht.lenK ht.nodes le_rfl
      M p o HB Hmax hblk)

theorem pqCodec_desOK (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) {w B_A : Nat}
    (hw : 64 ≤ w) {t : Ty pqAtomicSig} (ht : DesTy t)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB : Nat)
    (hblk : BlockAt p o ((pqCodec S b w B_A).des t o)) :
    DesOK (spec := spec) w M sEnc p o ((pqCodec S b w B_A).desLen t) HB (pqCodec S b w B_A).tD t
      (fun bs v => InWord w t (fun _ => True) bs v ∧ t.Fits (2 * pqW S b B_A) v) :=
  listPhaseCodec_desOK_fits (by omega) (pqK_le hw) ht.flat (tyFlat_noTbl t ht.flat) ht.lenK
    ht.nodes le_rfl M p o HB hblk

end Contracts

attribute [local instance] wireAnsOfCod

abbrev T1SingleTV {ι : Type} {T : OracleSpec ι} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} (S : SignalPqxdh.Setup)
    (b : SignalPqxdh.QueryBudget) (I : Iface pqAtomicSig T)
    (hI : I.smp = atomicBaseSamplers 0 Empty) (tc : TagCode I.Tag)
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (w : Nat) (hw : 64 ≤ w)
    (B_A : Nat) (cc : CodecCode pqAtomicSig) (FB HB dst cC cC0 L : Nat) : Prop :=
  let c := SignalPqxdh.Security.stepCostBudget S b
  let q := b.q_total
  let W := 2 * (c + q + 1) * (B_A + 1)
  let P := pqProg1 I hI tc R w hw B_A c q cc FB HB dst
  P.tInit + q * P.tStep + P.tFin ≤
      36 * 31162 * (R.totalCost q + R.ioTotal q (2 * W)) +
        (2 * cC + 2 * cC0 + 18) * (q + 1) * (2 * W + 1) + 15 ∧
    P.tInit + q * P.tStep + P.tFin ≤
      576 * 31162 * timeBudget c W + (2 * cC + 2 * cC0 + 18) * (q + 1) * (2 * W + 1) + 15 ∧
    (letI := wordSigmaCodec w I.dom tc.enc tc.dec
     letI : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (I.cod q.1).denote) :=
       wordAnsCodec w I.dom I.cod tc.enc tc.dec
     ∀ (Q_in : G.Domain → Prop)
       (ws : TransducerWireSpec G (fun q : (Σ g : I.Tag, (I.dom g).denote) => (I.cod q.1).denote)
         T rIn.denote aIn.denote aOut.denote out.denote),
       (∀ u, ws.bridge.fwdUnif u = I.fwdU u) →
       (∀ (g : I.Tag) (x : (I.dom g).denote),
         ws.bridge.fwdChal ⟨g, x⟩ = I.dec g x <$> (liftM (T.query (I.enc g x)) : OracleComp T _)) →
       ∀ (Δ : Nat) (x : rIn.denote) (Reach : Nat → R.σ.denote → Prop),
         PqResid1 (opB := opBlobB 2) (qa := pqAnyB) (ql := pqLenB) w (pqM w) sEnc (fsWordA w B_A I) Q_in (pqE w hw) (pqEC I hI tc w B_A) R cc
           FB HB dst (compSum (pqSw I B_A w) R.init) (compSum (pqSw I B_A w) R.handle)
           (compSum (pqSw I B_A w) R.finish) Δ ws Reach x q W L (B_A + w + 66) →
         ∀ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} {σ : Type}
           (chal : QueryImpl T (StateT σ (OracleComp spec'))) (Inv : σ → Prop),
           (∀ (u : unifSpec.Domain) (s : σ), Inv s →
             ∀ p ∈ support ((simulateQ chal (I.fwdU u)).run s), Inv p.2) →
           (∀ (g : I.Tag) (x : (I.dom g).denote) (s : σ), Inv s →
             ∀ p ∈ support ((simulateQ chal
                 (I.dec g x <$> (liftM (T.query (I.enc g x)) : OracleComp T _))).run s),
               (@MainSecurity.BitCodec.encode _ ((I.cod g).wordCodec w) p.1).length ≤ B_A ∧ Inv p.2) →
           ∀ (s₀ : σ), Inv s₀ →
           ∀ (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote),
             (∀ a, IsQueryBoundP (Adv a) (fun t => t.isRight = true) q) →
             (∀ a, IsQueryBound (Adv a) () (fun t _ => Sum.elim (fun _ => True) Q_in t)
               (fun _ _ => ())) →
             (simulateQ chal (P.eval w (pqM w) ws Adv x q)).run s₀ =
               (simulateQ chal (R.eval Adv x)).run s₀)

theorem t1_sig_pq (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) (hq : 1 ≤ b.q_total)
    (w : Nat) (hw : 64 ≤ w) (hw' : w ≤ 192) (B_A : Nat) (hB : B_A < 2 ^ w) (FB HB dst : Nat) :
    CodecTys1 (sigKeyInd1KeyKindAtomicProg S b) ∧
    T1SingleTV S b _root_.ReductionDsl.pqSigAndDdhIface rfl pqSigAndDdhTC
      (sigKeyInd1KeyKindAtomicProg S b) w hw B_A (pqCodec S b w B_A) FB HB dst (pqCCq b)
      (pqCC0q b) (pqL b) := by
  have hfuel : (pqCodec S b w B_A).tD + (pqCodec S b w B_A).tS ≤
      pqCCq b * (2 * pqW S b B_A + 1) + pqCC0q b := by
    have h := listPhaseCodec_fuel (S := pqAtomicSig) w 147 120 1153 1170 (pqL b) (pqW S b B_A)
    rw [pqCC_num, pqCC0_num] at h; exact h
  exact ⟨codecTys1_of (R := sigKeyInd1KeyKindAtomicProg S b) chk_sig,
    t1_single_tv S b hq pqSigAndDdhIface_shape rfl pqSigAndDdhTC (sigKeyInd1KeyKindAtomicProg S b)
      (ioHonest_keyInd_sigAndDdh S)
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBounds.sigKeyInd1KeyKindAtomicProg_totalCost_le S b)
      w hw hw' (sig_red S b hw) B_A hB (pqCodec S b w B_A) FB HB dst (pqCCq b) (pqCC0q b) (pqL b)
      hfuel⟩

end Computational.Proofs.WordRAM.Compile.PqHeadlineT1Codec
