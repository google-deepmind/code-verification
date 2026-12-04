/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.PqPrimAnsBound
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhPrimBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHProgRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHProgRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndKHQueryCaps

/-!
# `KeyInd` sig/gdh re-pointed at the truncating normalizer (`CanonKiCompInst`)

Untrusted, proofs only. Parallel (`…T`) copies of the `KeyInd` sig/gdh canonical reductions that
use `CanonKiTrunc.canonKiTruncR` in place of `canonAuthSigDdhR`; the originals (consumed by
`PqCanonRes` / `PqCanonFuels`) are left untouched.

1. `DeclGood` discharge: `declGood_capChalS_sigReal` / `declGood_capChalS_gdhReal` (`Inv := True`,
   `AnsDeclOn` from `CryptoWellFormedPrimitivesδ` via `PqPrimAnsBound.codShort_primVal`,
   `sigSign_length` and the `capQ₀` defaults).
2. `canonKiTSigR` / `canonKiTGdhR` (`= reSampR fs (canonKiTruncR tightWidths …)`).
3. `CanonKeyIndKernelSimHT` and `keyIndAdvLink_of_canonKernelSimHT`: the headline `KeyIndAdvLink`
   with `DeclGood` added to the sig/gdh `Good₁` classes and one `reSampR_canonKiTruncR_runEqD` step.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst

open OracleComp OracleSpec
open _root_.MainSecurity (RAMMacros RAMWordWindow capQ)
open _root_.ReductionDsl (Comp Ty PTag pqAtomicSig GameCodec TwoStageCostedReduction pqAtomicOps)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ KeyIndAdversary PrimBaseSpec
  PrimQuery Primitives QueryBudget Setup gdhPrimQueryBudget gdhQueryBudget isDdhChalQuery isPrimQuery
  isSigChalQuery primBaseImpl primQueryBudget sigAndDdhSpec isPrimQuery₀)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (gdhWire keyIndGame shcrWire sigWire)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (pqxdhKeyInd1KeyKindCostedSims)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH shcrKeyInd1KeyKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH
  (sigKeyInd1KeyKindAtomicProgH_primBounded_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhPrimBoundsH
  (fgKeyInd1KeyGapDhKindAtomicProgH_primBounded_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (absorb_primBaseImpl_add absorb_primBaseImpl_liftTarget_add primBaseImpl_inr primElimL primVal
   primImpl_eq_pure)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHProgRefine
  (sigKeyInd1KeyKindAtomicProgH_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHProgRefine
  (fgKeyInd1KeyGapDhKindAtomicProgH_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndShcrKHProgRefine
  (shcrKeyInd1KeyKindAtomicProgH_q_prim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthElimClosed (shcrKeyInd1KeyKindAtomicProgH_shcr_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndKHQueryCaps
  (fgKeyInd1KeyGapDhKindAtomicProgH_ddhCap fgKeyInd1KeyGapDhKindAtomicProgH_sigCap
   sigKeyInd1KeyKindAtomicProgH_ddhCap sigKeyInd1KeyKindAtomicProgH_sigCap)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif liftImpl run_liftImpl)
open Computational.Proofs.WordRAM.Compile.Interface (wireBridge)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (capDefault)
open Computational.Proofs.WordRAM.Form1.PqPrimAnsBound (CodShort codShort_primVal codShort_default
  sigSign_length)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferPrim (PrimFree PrimOnly)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferPrimS (coinUnif_capChalS_primL
  implS_prim_liftTarget_add runEqD2_reSampR2 runEqD_capQ_primElim)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD RunEqD2 gdhReal shcrYOK
  sigReal)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthR2 pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (KeyIndAdvLink KeyIndReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest ShcrIn₁Honest
  SigInHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 KernelSim2
  answersInSInv_keyIndGdhReal answersInSInv_keyIndPrim_capChalS answersInSInv_keyIndSigReal
  capQ₀_eq_capQ coinUnif_gdhReal coinUnif_primBaseImpl coinUnif_sigReal
  keyIndPrimAnsPred keyIndPrimAnsPred_default keyIndPrimAnsPred_primBaseImpl keyIndSigDdhAnsPred
  pqBaseSampFn pqBaseSampFn_deq pqPrimToAuthR2_totalQueries primBaseImpl_inl
  reSampR2_authPrim_primBounded runEqD2_pqPrimToAuthR2 runEqD2_wire_of_kernelSim2
  runEqD_of_coinDropRel_primElimL runEqD_pqSigDdhToAuthR runEqD_reSampR
  runEqD_wire_of_kernelSim1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthPrimR2 canonAuthPTag
  canonAuthPrimC canonAuthPrimC_queries
  pqAuthPrimWireSecW pqAuthSigDdhWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (reSampR2_canonAuthPrimR2_runEqD2
  shcrKH_toAuth_inRange sigKH_toAuth_inRange gdhKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedBounded_gdh
  clampFixedBounded_of_shcrYOK clampFixedBounded_shcr1 clampFixedBounded_sig clampIn1
  clampIn1_eval clampIn2 pqPrimToAuthR2_clampIn2 pqSigDdhToAuthR_clampIn1 redQueriesIn2_clampIn2
  redQueriesIn_clampIn1 runEqD2_clampIn2 totalQueries_clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativePrimAns
  keyIndNativePrimAns_of_ansPred keyIndNativeSigDdhAns keyIndNativeSigDdhAns_of_ansPred
  kernelSim1_mono_ans kernelSim2_mono_ans pqAuthPrim_tight_wireCompat pqAuthSigDdh_tight_wireCompat)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (DeclLe)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (KiTruncTag canonKiTruncR AnsDeclOn
  DeclGood InvPres reSampR_canonKiTruncR_runEqD)

/-! ## 1. `DeclGood` at `capChalS ∘ sigReal` / `capChalS ∘ liftImpl gdhReal` -/

section DeclGoodDischarge

/-- `CodShort` on a handshake `PTag` is exactly `DeclLe` at its declared codomain. -/
theorem declLe_of_codShort (t : PTag) (v : (pqAuthSigAndDdhIface.cod (.inl (.inl t))).denote)
    (h : CodShort t v) : DeclLe (pqAuthSigAndDdhIface.cod (.inl (.inl t))) v := by
  cases t <;> exact h

/-- `capQ₀` default answers are declared-width on every `KiTruncTag`. -/
theorem declLe_default (g : pqAuthSigAndDdhIface.Tag) (hg : KiTruncTag g)
    (x : (pqAuthSigAndDdhIface.dom g).denote) :
    DeclLe (pqAuthSigAndDdhIface.cod g)
      (pqAuthSigAndDdhIface.dec g x
        (capDefault (PrimBaseSpec + sigAndDdhSpec) (pqAuthSigAndDdhIface.enc g x))) := by
  rcases g with (t | t) | (m | u)
  · exact declLe_of_codShort t _ (codShort_default t x)
  · exact hg.elim
  · exact Nat.zero_le _
  · exact hg.elim

/-- `AnsDeclOn` transports through `AdvTransfer.capChalS` with `capQ₀` defaults. -/
theorem ansDeclOn_capChalS {k : ℕ} (ps : Fin k → (PrimBaseSpec + sigAndDdhSpec).Domain → Bool)
    {σ : Type} (impl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) (StateT σ ProbComp))
    (Inv : σ → Prop) (h : AnsDeclOn impl Inv) :
    AnsDeclOn (AdvTransfer.capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec)) impl)
      (fun bs => Inv bs.2) := by
  intro g hg x bs hs p hp
  change p ∈ support (if ∃ j, ps j (pqAuthSigAndDdhIface.enc g x) = true ∧ bs.1 j = 0 then
      pure (capDefault (PrimBaseSpec + sigAndDdhSpec) (pqAuthSigAndDdhIface.enc g x), bs)
    else (fun q => (q.1, (_root_.MainSecurity.capDec ps (pqAuthSigAndDdhIface.enc g x) bs.1,
      q.2))) <$> (impl (pqAuthSigAndDdhIface.enc g x)).run bs.2) at hp
  split_ifs at hp
  · rw [support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact declLe_default g hg x
  · rw [support_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact h g hg x bs.2 hs q hq

/-- Honest `sigReal` answers are declared-width (`Inv := True`). -/
theorem ansDeclOn_sigReal {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :
    AnsDeclOn (sigReal P isValidDhTriple sk) (fun _ => True) := by
  intro g hg x s _
  rcases g with (t | t) | (m | u)
  · have heq : (sigReal P isValidDhTriple sk
        (Sum.inl (Sum.inr (PTag.enc (ℓ := 0) (Pt := Empty) t x)))).run s =
        pure (primVal P (PTag.enc (ℓ := 0) (Pt := Empty) t x), s) := by
      change (StateT.lift (_root_.SignalPqxdh.primImpl P
        (PTag.enc (ℓ := 0) (Pt := Empty) t x))).run s = _
      rw [primImpl_eq_pure, StateT.run_lift, pure_bind]
    change ∀ p ∈ support ((sigReal P isValidDhTriple sk
        (Sum.inl (Sum.inr (PTag.enc (ℓ := 0) (Pt := Empty) t x)))).run s),
      DeclLe (pqAuthSigAndDdhIface.cod (.inl (.inl t)))
        (PTag.dec (ℓ := 0) (Pt := Empty) t x p.1)
    rw [heq]
    intro p hp
    rw [support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact declLe_of_codShort t _ (codShort_primVal hP t x)
  · exact hg.elim
  · change ∀ p ∈ support ((do
        let r ← liftM _root_.SignalPqxdh.sampleRandom64
        let sig := P.sigSign sk x r
        modify (x :: ·)
        return sig : StateT (List Bytes) ProbComp Bytes).run s), List.length (α := UInt8) p.1 ≤ 64
    intro p hp
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hp
    obtain ⟨r, -, _, -, rfl⟩ := hp
    exact (sigSign_length hP sk x r).le
  · exact hg.elim

/-- Honest `liftImpl gdhReal` answers are declared-width (`Inv := True`). -/
theorem ansDeclOn_gdhReal {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sc : Bytes) :
    AnsDeclOn (liftImpl (gdhReal P isValidDhTriple sc)) (fun _ => True) := by
  intro g hg x s _ p hp
  have hp' : ∃ u ∈ support (gdhReal P isValidDhTriple sc (pqAuthSigAndDdhIface.enc g x)),
      p = (u, s) := by
    dsimp only [liftImpl] at hp
    rw [StateT.run_lift] at hp
    simpa [map_eq_bind_pure_comp] using hp
  obtain ⟨u, hu, rfl⟩ := hp'
  clear hp
  show DeclLe (pqAuthSigAndDdhIface.cod g) (pqAuthSigAndDdhIface.dec g x u)
  revert u
  rcases g with (t | t) | (m | u0)
  · have heq : gdhReal P isValidDhTriple sc
        (Sum.inl (Sum.inr (PTag.enc (ℓ := 0) (Pt := Empty) t x))) =
        pure (primVal P (PTag.enc (ℓ := 0) (Pt := Empty) t x)) :=
      primImpl_eq_pure P _
    change ∀ u ∈ support (gdhReal P isValidDhTriple sc
        (Sum.inl (Sum.inr (PTag.enc (ℓ := 0) (Pt := Empty) t x)))),
      DeclLe (pqAuthSigAndDdhIface.cod (.inl (.inl t))) (PTag.dec (ℓ := 0) (Pt := Empty) t x u)
    rw [heq]
    intro u hu
    rw [support_pure, Set.mem_singleton_iff] at hu
    subst hu
    exact declLe_of_codShort t _ (codShort_primVal hP t x)
  · exact hg.elim
  · change ∀ u ∈ support (_root_.SignalPqxdh.sampleRandom64 >>= fun r =>
        (pure (P.sigSign sc x r) : ProbComp Bytes)), List.length (α := UInt8) u ≤ 64
    intro u hu
    rw [mem_support_bind_iff] at hu
    obtain ⟨r, -, hr⟩ := hu
    rw [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact (sigSign_length hP sc x r).le
  · exact hg.elim

theorem declGood_capChalS_sigReal {k : ℕ} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (ps : Fin k → (PrimBaseSpec + sigAndDdhSpec).Domain → Bool) (bs : (Fin k → ℕ) × List Bytes) :
    DeclGood _ (AdvTransfer.capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec))
      (sigReal P isValidDhTriple sk)) bs :=
  ⟨fun _ => True, fun _ _ _ _ _ => trivial,
    ansDeclOn_capChalS ps _ (fun _ => True) (ansDeclOn_sigReal hP isValidDhTriple sk), trivial⟩

theorem declGood_capChalS_gdhReal {k : ℕ} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sc : Bytes)
    (ps : Fin k → (PrimBaseSpec + sigAndDdhSpec).Domain → Bool) (bs : (Fin k → ℕ) × Unit) :
    DeclGood _ (AdvTransfer.capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec))
      (liftImpl (gdhReal P isValidDhTriple sc))) bs :=
  ⟨fun _ => True, fun _ _ _ _ _ => trivial,
    ansDeclOn_capChalS ps _ (fun _ => True) (ansDeclOn_gdhReal hP isValidDhTriple sc), trivial⟩

end DeclGoodDischarge

/-! ## 2. Truncating `KeyInd` sig/gdh reductions -/

/-- `canonKiSigR` with `canonKiTruncR` in place of `canonAuthSigDdhR`. -/
@[expose] def canonKiTSigR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR (pqBaseSampFn w hw)
    (canonKiTruncR tightWidths
      (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))

/-- `canonKiGdhR` with `canonKiTruncR` in place of `canonAuthSigDdhR`. -/
@[expose] def canonKiTGdhR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR (pqBaseSampFn w hw)
    (canonKiTruncR tightWidths
      (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))

/-! ## 3. Headline `KeyIndAdvLink` through the truncating kernels -/

/-- `PqCanonSimHoles.CanonKeyIndKernelSimH` with sig/gdh kernels against `canonKiTruncR`. -/
structure CanonKeyIndKernelSimHT (S : Setup) (b : QueryBudget) (w cap : Nat) (hw : 0 < w)
    (R : KeyIndReds) (A : BoundedAdv (KeyIndAdversary S) b) : Prop where
  sig_kernel :
    ∀ pk : Bytes, SigInHonest pk →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
        (keyIndNativeSigDdhAns cap)
        (canonKiTruncR tightWidths
          (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
        (sigWire (keyIndGame S)) R.sig w b.q_total A.1.run pk
  gdh_kernel :
    ∀ U V : Bytes, GdhInHonest (U, V) →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
        (keyIndNativeSigDdhAns cap)
        (canonKiTruncR tightWidths
          (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
        (gdhWire (keyIndGame S)) R.gdh w b.q_total A.1.run (U, V)
  shcr_kernel :
    ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) → ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
        (keyIndNativePrimAns cap)
        (canonAuthPrimR2 tightWidths
          (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))
        (shcrYOK P) (shcrWire (keyIndGame S)) R.shcr w b.q_total A.1.run (pk, sk)

private theorem keyIndTruncArm_runEqD {S : Setup} {rIn out : Ty pqAtomicSig}
    {Cd : GameCodec pqAtomicSig (_root_.SignalPqxdh.keyIndSpec S)}
    {w nAns cap qFuel : Nat} (hw : 0 < w) (hwc : w ≤ cap) (hnc : nAns ≤ cap)
    (P0 : _root_.ReductionDsl.CostedReduction pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface
      (_root_.SignalPqxdh.keyIndSpec S) Cd rIn .unit .bool out)
    (wire : _root_.MainSecurity.TransducerWireSpec (_root_.SignalPqxdh.keyIndSpec S)
      (_root_.SignalPqxdh.primSpec + sigAndDdhSpec)
      (PrimBaseSpec + _root_.SignalPqxdh.Costed.sigAndDdhOracle.spec) rIn.denote Unit Bool
      out.denote)
    (hw_br : wire.bridge =
      _root_.MainSecurity.RAMBound.unifAssocBridge _root_.SignalPqxdh.primSpec sigAndDdhSpec)
    (R : _root_.MainSecurity.OracleRAMTransducer)
    (oa : OracleComp (unifSpec + _root_.SignalPqxdh.keyIndSpec S) Bool)
    (x : rIn.denote)
    (hInR : Computational.Proofs.WordRAM.Compile.CompileSimOn.RedQueriesIn
      (CanonComp.AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthR P0))
    (hClamp : PqCanonClampIn.clampFixedBounded rIn x)
    (hK0 : KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
      (keyIndNativeSigDdhAns cap)
      (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 P0))) wire R w qFuel oa x) :
    let Js := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)
    RunEqD (fun σ chal s =>
        (CoinUnif (fun m => Js.fwdU m) chal ∧
          ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge Js) (keyIndSigDdhAnsPred w nAns) Inv ∧ Inv s) ∧
        DeclGood σ chal s)
      (R.eval w RAMMacros.none wire (fun _ => oa) x qFuel) (P0.eval (fun _ => oa) x) := by
  let fs : SampFn pqAuthSigAndDdhIface := pqBaseSampFn w hw
  let Js := reSampI pqAuthSigAndDdhIface fs
  let R0 := pqSigDdhToAuthR (clampIn1 P0)
  let Rd := canonKiTruncR tightWidths R0
  let Good₁ : ImplClass (PrimBaseSpec + sigAndDdhSpec) := fun σ chal s =>
    (CoinUnif (fun m => Js.fwdU m) chal ∧
      ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge Js) (keyIndSigDdhAnsPred w nAns) Inv ∧ Inv s) ∧
    DeclGood σ chal s
  have hK := kernelSim1_mono_ans (pqAuthSigDdhWireSecW tightWidths) fs
    (fun _ _ _ => keyIndNativeSigDdhAns_of_ansPred hw hwc hnc) Rd wire R w qFuel oa x hK0
  have hWire0 : RunEqD Good₁ (R.eval w RAMMacros.none wire (fun _ => oa) x qFuel)
      ((reSampR fs Rd).eval (fun _ => oa) x) :=
    runEqD_wire_of_kernelSim1 (pqAuthSigDdhWireSecW tightWidths) pqAuthSigDdh_tight_wireCompat
      fs (keyIndSigDdhAnsPred w nAns) Rd wire hw_br R w qFuel oa x hK (Good := Good₁)
      (fun _ _ _ hg => hg.1.2)
  have hTr : RunEqD Good₁ ((reSampR fs Rd).eval (fun _ => oa) x)
      ((reSampR fs R0).eval (fun _ => oa) x) :=
    reSampR_canonKiTruncR_runEqD tightWidths fs R0
      (by dsimp only [R0]; rw [pqSigDdhToAuthR_clampIn1]; exact redQueriesIn_clampIn1 _ _ hInR)
      _ x (fun _ _ _ hg => hg.2)
  have h0 : RunEqD Good₁ ((reSampR fs R0).eval (fun _ => oa) x)
      ((clampIn1 P0).eval (fun _ => oa) x) :=
    (runEqD_reSampR fs (pqBaseSampFn_deq w hw) R0 oa x (fun _ _ _ hg => hg.1.1)).trans
      (runEqD_pqSigDdhToAuthR (clampIn1 P0) oa x)
  rw [clampIn1_eval _ _ hClamp] at h0
  exact hWire0.trans (hTr.trans h0)

/-- **Unconditional `KeyIndAdvLink` from truncated `CanonKeyIndKernelSimHT`:**
discharges `KeyInd.sig`, hoisted `KeyInd.shcr`, and `KeyInd.gdh`. -/
theorem keyIndAdvLink_of_canonKernelSimHT {S : Setup} {b : QueryBudget} {w nAns cap : Nat}
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (hwc : w ≤ cap) (hnc : nAns ≤ cap)
    {R : KeyIndReds} {A : BoundedAdv (KeyIndAdversary S) b}
    (hSim : CanonKeyIndKernelSimHT S b w cap hw R A) :
    KeyIndAdvLink S (pqxdhKeyInd1KeyKindCostedSims S).eval b w R A := by
  let Js := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)
  let GoodT : Primitives → ImplClass (PrimBaseSpec + sigAndDdhSpec) := fun _ σ chal s =>
    (CoinUnif (fun m => Js.fwdU m) chal ∧
      ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge Js) (keyIndSigDdhAnsPred w nAns) Inv ∧ Inv s) ∧
    DeclGood σ chal s
  refine Link.keyIndAdvLink_of_armRunEq GoodT GoodT ?_ ?_ ?_ ?_ ?_
  · intro P hP pk hpk
    have hpkLen : SigInHonest pk := by
      obtain ⟨sk0, hsk0⟩ := hpk; exact hsk0 ▸ (hP.x25519Base_len sk0).le
    exact keyIndTruncArm_runEqD hw hwc hnc (sigKeyInd1KeyKindAtomicProgH S b)
      (sigWire (keyIndGame S)) rfl R.sig A.1.run pk (sigKH_toAuth_inRange S b)
      (clampFixedBounded_sig hpkLen) (hSim.sig_kernel pk hpkLen)
  · intro P hP sk
    exact ⟨⟨coinUnif_capChalS_primL _ _ Link.sigCap_coin_false _
        (coinUnif_sigReal P P.isValidDhTriple sk),
      fun _ => True, answersInSInv_keyIndSigReal hP P.isValidDhTriple sk hw h12 h16 _, trivial⟩,
      declGood_capChalS_sigReal hP P.isValidDhTriple sk _ _⟩
  · intro P hP pk sk hkp
    exact PqCanonSimHoles.keyIndShcrH_runEqD2_canon hw h12 h16 hwc hnc hP hkp
      (hSim.shcr_kernel pk sk hkp P hP)
  · intro P hP U V hUV
    have hUVLen : GdhInHonest (U, V) := by
      obtain ⟨⟨u0, hu0⟩, ⟨v0, hv0⟩⟩ := hUV
      exact ⟨hu0 ▸ (hP.x25519Base_len u0).le, hv0 ▸ (hP.x25519Base_len v0).le⟩
    exact keyIndTruncArm_runEqD hw hwc hnc (fgKeyInd1KeyGapDhKindAtomicProgH S b)
      (gdhWire (keyIndGame S)) rfl R.gdh A.1.run (U, V) (gdhKH_toAuth_inRange S b)
      (clampFixedBounded_gdh (uv := (U, V)) hUVLen) (hSim.gdh_kernel U V hUVLen)
  · intro P hP sc
    exact ⟨⟨coinUnif_capChalS_primL _ _ Link.gdhCap_coin_false _
        (coinUnif_gdhReal P P.isValidDhTriple sc),
      fun _ => True, answersInSInv_keyIndGdhReal hP P.isValidDhTriple sc hw h12 h16 _, trivial⟩,
      declGood_capChalS_gdhReal hP P.isValidDhTriple sc _ _⟩

/-- `KeyIndAdvLinkSpqr` directly from `CanonKeyIndKernelSimHT` at `cap := keyIndAnsCap = 2 ^ 17`
under `RAMWordWindow w` (parallel to `PqCanonSimHoles.keyIndAdvLinkSpqr_of_canonKernelSimH`). -/
theorem keyIndAdvLinkSpqr_of_canonKernelSimHT {S : Setup} {b : QueryBudget} {w : Nat}
    (hW : RAMWordWindow w) {R : KeyIndReds}
    {A : BoundedAdv (KeyIndAdversary S) b}
    (hSim : CanonKeyIndKernelSimHT S b w PqCanonSimHoles.keyIndAnsCap (by have := hW.1; omega)
      R A) :
    UnboundedAssembly.KeyIndAdvLinkSpqr S (pqxdhKeyInd1KeyKindCostedSims S).eval b w R A := by
  have hw := hW.1
  have hw' := hW.2
  exact fun P hP _ =>
    keyIndAdvLink_of_canonKernelSimHT (nAns := PqCanonSimHoles.keyIndAnsCap) (by omega)
      (by unfold PqCanonSimHoles.keyIndAnsCap; omega) (by decide)
      (by unfold PqCanonSimHoles.keyIndAnsCap; omega) le_rfl hSim P hP

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst

