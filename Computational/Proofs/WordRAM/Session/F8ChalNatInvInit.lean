/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted -- proof-setup: allow-public-import simFig8HaltedInitC appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimSuppC -- proof-setup: allow-public-import SuppC and liftSessReC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SimFig8Extra51 -- proof-setup: allow-public-import the hNInit premise shape (fig8ChalAnsA_opCap, fig8AnsCap, fig8CapNat, pos_of_ramWordWindow) appears in exported signatures
public import Computational.Proofs.WordRAM.Session.F8ChalNatInvDef -- proof-setup: allow-public-import F8ChalNatInv appears in exported signatures

/-!
# `F8ChalNatInv` holds at the `#51` (`simFig8`) halted init (#22, #51)

Untrusted, proofs only. Every `SuppC` output of `simFig8HaltedInitC` (for **any** operator table)
satisfies the challenger-nat invariant `F8ChalNatInv qep`: the initial mirror has epochs `(0, 0)`
and no transcript, `ssHonest` is empty, and the only ghost chain has epoch `0`. The wrapper
`f8ChalNatInv_init` is exactly the `hNInit` premise of `SimFig8Extra51.f8Extra_init` at
`N := F8ChalNatInv qep`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.F8ChalNatInvInit

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.ReductionDsl (Env Ty atomicSessionOps fig8SmIface)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simFig8HaltedInitC simHaltedT)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (liftSessReC)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fig8ChalAnsA_opCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (SuppC suppE_eq_eval_of_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppC (gsupp_liftSessReC_sub_suppC)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvDef (F8ChalNatInv)

/-- **Init (SuppC level).** For every operator table `tbl`, every `SuppC` output of
`simFig8HaltedInitC` satisfies `F8ChalNatInv qep` on its state component. -/
theorem f8ChalNatInv_initSuppC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T') (qep : ℕ)
    (ρ : Env [Ty.unit]) :
    ∀ v, SuppC tbl (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ρ v →
      F8ChalNatInv qep v.2 := by
  intro v hv
  obtain ⟨_, _, hret⟩ := hv
  obtain ⟨_, _, _, ⟨vs, _, hs, _, rfl⟩, rfl⟩ := hret
  obtain ⟨_, _, hbody⟩ := hs
  obtain ⟨vb, _, hb, _, rfl⟩ := hbody
  obtain ⟨vm, _, hm, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨vh, _, hh, ⟨vch, _, hch, _, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hb
  have hm' := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hm
  have hh' := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hh
  have hch' := suppE_eq_eval_of_qFree tbl _ _ (by rfl) hch
  subst hm' hh' hch'
  refine ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ hr => absurd hr List.not_mem_nil, fun g hg => ?_,
    fun _ hg => absurd hg List.not_mem_nil, fun _ hw => absurd hw List.not_mem_nil⟩
  rcases List.mem_singleton.mp hg with rfl
  exact Nat.two_pow_pos 60

/-- **Init (`hNInit` shape).** Exactly the `hNInit` premise of `SimFig8Extra51.f8Extra_init` at
`N := F8ChalNatInv qep`. -/
theorem f8ChalNatInv_init {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep : ℕ) :
    ∀ v ∈ gsupp (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
        (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (pos_of_ramWordWindow hWin)
          (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)) (.cons () .nil)),
      F8ChalNatInv qep v.2 := fun v hv =>
  f8ChalNatInv_initSuppC C K Dh encPt encT decT lam _ qep _ v
    (gsupp_liftSessReC_sub_suppC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) _ _ _ _ hv)

end Computational.Proofs.WordRAM.Session.F8ChalNatInvInit
