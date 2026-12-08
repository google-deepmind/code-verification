/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs
public import Computational.Proofs.ReductionDsl.OpQueryWire  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.LiftCompileJ  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.WireBijIso  -- proof-setup: allow-public-import

/-!
# Target wire bijections and bridge compatibility for multi-session composition (SC5, untrusted)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.WireBij

open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec unifBridge)
open _root_.ReductionDsl (Ops Iface atomicSig drKeyV drKeyOfV hdrV hdrOfV bundleV bundleOfV
  sidV sidOfV keyIndQT keyIndRT keyIndQenc keyIndQdec keyIndRenc keyIndRdec
  partyToBool boolToParty recvResultEnc recvResultDec E2EKeyIndTag E2ESessionTag
  e2eKeyIndTargetIface e2eSessionTargetIface)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.SM (RecvResult)
open CryptoVerification.E2E.RAM (MPrimG SessG)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl RestQ TEmbed liftIface WireBij)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij WireIso.ofBij_bridge)

/-! ## 1. Value-tuple bijections for `KeyInd` (`e2eKeyIndTargetIface`) -/

section KeyInd

variable {ℓ : ℕ} {Pt : Type}

@[simp] theorem bundleOfV_bundleV (b : SignalPqxdh.PreKeyBundleInput) :
    bundleOfV (ℓ := ℓ) (Pt := Pt) (bundleV (ℓ := ℓ) (Pt := Pt) b) = b := by
  cases b; rfl

@[simp] theorem bundleV_bundleOfV (v : (_root_.ReductionDsl.bundleT (ℓ := ℓ) (Pt := Pt)).denote) :
    bundleV (ℓ := ℓ) (Pt := Pt) (bundleOfV (ℓ := ℓ) (Pt := Pt) v) = v := by
  rcases v with ⟨_, _, _, _, _, _, _, _⟩; rfl

@[simp] theorem hdrOfV_hdrV (h : SignalPqxdh.HandshakeHdr) :
    hdrOfV (ℓ := ℓ) (Pt := Pt) (hdrV (ℓ := ℓ) (Pt := Pt) h) = h := by
  cases h; rfl

@[simp] theorem hdrV_hdrOfV (v : (_root_.ReductionDsl.hdrT (ℓ := ℓ) (Pt := Pt)).denote) :
    hdrV (ℓ := ℓ) (Pt := Pt) (hdrOfV (ℓ := ℓ) (Pt := Pt) v) = v := by
  rcases v with ⟨_, _, _, _, _, _⟩; rfl

@[simp] theorem drKeyOfV_drKeyV (dk : SignalPqxdh.DRKey) :
    drKeyOfV (ℓ := ℓ) (Pt := Pt) (drKeyV (ℓ := ℓ) (Pt := Pt) dk) = dk := by
  cases dk; rfl

@[simp] theorem drKeyV_drKeyOfV (v : (_root_.ReductionDsl.drKeyT (ℓ := ℓ) (Pt := Pt)).denote) :
    drKeyV (ℓ := ℓ) (Pt := Pt) (drKeyOfV (ℓ := ℓ) (Pt := Pt) v) = v := by
  rcases v with ⟨_, _, _⟩; rfl

@[simp] theorem sidOfV_sidV {S : SignalPqxdh.Setup} (sid : SignalPqxdh.SessionId S) :
    sidOfV (ℓ := ℓ) (Pt := Pt) (sidV (ℓ := ℓ) (Pt := Pt) sid) = sid := by
  cases sid <;> rfl

@[simp] theorem sidV_sidOfV {S : SignalPqxdh.Setup}
    (v : (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S).denote) :
    sidV (ℓ := ℓ) (Pt := Pt) (sidOfV (ℓ := ℓ) (Pt := Pt) v) = v := by
  rcases v with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl

@[simp] theorem keyIndQdec_keyIndQenc {S : SignalPqxdh.Setup} (q : SignalPqxdh.KeyIndQuery S) :
    keyIndQdec (ℓ := ℓ) (Pt := Pt) (keyIndQenc (ℓ := ℓ) (Pt := Pt) q) = q := by
  cases q <;> simp [keyIndQenc, keyIndQdec]

@[simp] theorem keyIndQenc_keyIndQdec {S : SignalPqxdh.Setup}
    (x : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote) :
    keyIndQenc (ℓ := ℓ) (Pt := Pt) (keyIndQdec (ℓ := ℓ) (Pt := Pt) x) = x := by
  rcases x with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ |
    _ | _ | ⟨⟩ | _ | _ | ⟨_, _⟩ <;> simp [keyIndQdec, keyIndQenc]

@[simp] theorem keyIndRdec_keyIndRenc (r : SignalPqxdh.KeyIndResponse) :
    keyIndRdec (ℓ := ℓ) (Pt := Pt) (keyIndRenc (ℓ := ℓ) (Pt := Pt) r) = r := by
  cases r <;> simp [keyIndRenc, keyIndRdec]

@[simp] theorem keyIndRenc_keyIndRdec (y : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote) :
    keyIndRenc (ℓ := ℓ) (Pt := Pt) (keyIndRdec (ℓ := ℓ) (Pt := Pt) y) = y := by
  rcases y with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | _ | ⟨_, _⟩ | ⟨⟩ | _ | ⟨_, _, _, _⟩ | _ <;>
    simp [keyIndRdec, keyIndRenc]

/-- Exact wire bijection for `e2eKeyIndTargetIface S ℓ Pt` onto `SignalPqxdh.keyIndSpec S`. -/
@[expose] def e2eKeyIndWireBij (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) :
    WireBij (SignalPqxdh.keyIndSpec S) (e2eKeyIndTargetIface S ℓ Pt) where
  toQ | .keyInd, x => keyIndQdec (ℓ := ℓ) (Pt := Pt) x
  enc_eq | .keyInd, _ => rfl
  ofQ q := ⟨.keyInd, keyIndQenc (ℓ := ℓ) (Pt := Pt) q⟩
  ofQ_toQ | .keyInd, x => Sigma.ext rfl (heq_of_eq (keyIndQenc_keyIndQdec x))
  toQ_ofQ q := keyIndQdec_keyIndQenc q
  ansBack | .keyInd, _, r => keyIndRenc (ℓ := ℓ) (Pt := Pt) r
  dec_heq | .keyInd, _ => HEq.rfl
  ansFwd | .keyInd, _, b => keyIndRdec (ℓ := ℓ) (Pt := Pt) b
  back_fwd | .keyInd, _, b => keyIndRenc_keyIndRdec b
  fwd_back | .keyInd, _, a => keyIndRdec_keyIndRenc a

end KeyInd

/-! ## 2. Value-tuple bijections for single-session `SM.spec` (`e2eSessionTargetIface`) -/

section Session

variable {ℓ : ℕ} {Pt : Type}

@[simp] theorem partyToBool_boolToParty (b : Bool) : partyToBool (boolToParty b) = b := by
  cases b <;> rfl

@[simp] theorem boolToParty_partyToBool (p : Party) : boolToParty (partyToBool p) = p := by
  cases p <;> rfl

@[simp] theorem recvResultDec_recvResultEnc (r : RecvResult (Plain ℓ)) :
    recvResultDec (ℓ := ℓ) (Pt := Pt) (recvResultEnc (ℓ := ℓ) (Pt := Pt) r) = r := by
  cases r <;> rfl

@[simp] theorem recvResultEnc_recvResultDec :
    ∀ y : (_root_.ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt)).denote,
      recvResultEnc (ℓ := ℓ) (Pt := Pt) (recvResultDec (ℓ := ℓ) (Pt := Pt) y) = y
  | .inl () | .inr (_, (_, _)) => rfl

@[expose] def e2eSessionToQ (ℓ : ℕ) (Pt : Type) :
    (g : E2ESessionTag) → ((e2eSessionTargetIface ℓ Pt).dom g).denote → (SessG ℓ).Domain
  | .tr, (p, (m, r)) => .inl (.inl (.inl (.inl (boolToParty p, m, r))))
  | .ch, (p, (m0, (m1, r))) => .inl (.inl (.inl (.inr (boolToParty p, m0, m1, r))))
  | .dl, (p, c) => .inl (.inl (.inr (boolToParty p, c)))
  | .ij, (p, c) => .inl (.inr (boolToParty p, c))
  | .cr, p => .inr (boolToParty p)

@[expose] def e2eSessionOfQ (ℓ : ℕ) (Pt : Type) :
    (SessG ℓ).Domain → Σ g : E2ESessionTag, ((e2eSessionTargetIface ℓ Pt).dom g).denote
  | .inl (.inl (.inl (.inl (p, m, r)))) => ⟨.tr, (partyToBool p, (m, r))⟩
  | .inl (.inl (.inl (.inr (p, m0, m1, r)))) => ⟨.ch, (partyToBool p, (m0, (m1, r)))⟩
  | .inl (.inl (.inr (p, c))) => ⟨.dl, (partyToBool p, c)⟩
  | .inl (.inr (p, c)) => ⟨.ij, (partyToBool p, c)⟩
  | .inr p => ⟨.cr, partyToBool p⟩

@[expose] def e2eSessionAnsBack (ℓ : ℕ) (Pt : Type) :
    (g : E2ESessionTag) → (x : ((e2eSessionTargetIface ℓ Pt).dom g).denote) →
      (SessG ℓ).Range (e2eSessionToQ ℓ Pt g x) → ((e2eSessionTargetIface ℓ Pt).cod g).denote
  | .tr, _, r | .ch, _, r | .cr, _, r => r
  | .dl, _, r | .ij, _, r => r.map (recvResultEnc (ℓ := ℓ) (Pt := Pt))

@[expose] def e2eSessionAnsFwd (ℓ : ℕ) (Pt : Type) :
    (g : E2ESessionTag) → (x : ((e2eSessionTargetIface ℓ Pt).dom g).denote) →
      ((e2eSessionTargetIface ℓ Pt).cod g).denote → (SessG ℓ).Range (e2eSessionToQ ℓ Pt g x)
  | .tr, _, b | .ch, _, b | .cr, _, b => b
  | .dl, _, b | .ij, _, b => b.map (recvResultDec (ℓ := ℓ) (Pt := Pt))

/-- Exact wire bijection for `e2eSessionTargetIface ℓ Pt` onto `SessG ℓ`. -/
@[expose] def e2eSessionWireBij (ℓ : ℕ) (Pt : Type) :
    WireBij (SessG ℓ) (e2eSessionTargetIface ℓ Pt) where
  toQ := e2eSessionToQ ℓ Pt
  enc_eq g _ := by cases g <;> rfl
  ofQ := e2eSessionOfQ ℓ Pt
  ofQ_toQ g x := by cases g <;> simp [e2eSessionToQ, e2eSessionOfQ]
  toQ_ofQ q := by
    rcases q with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _ <;>
      simp [e2eSessionToQ, e2eSessionOfQ]
  ansBack := e2eSessionAnsBack ℓ Pt
  dec_heq g _ := by cases g <;> exact HEq.rfl
  ansFwd := e2eSessionAnsFwd ℓ Pt
  back_fwd g _ b := by cases g <;> (try cases b) <;> simp [e2eSessionAnsBack, e2eSessionAnsFwd]
  fwd_back g _ a := by
    cases g <;> (try cases a) <;> simp [e2eSessionAnsBack, e2eSessionAnsFwd] <;> rfl

end Session

/-! ## 3. Bridge compatibility with `unifBridge` -/

theorem bridgeCompatJ_ofBij_unifBridge {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec (MPrimG ℓ Pt + W).Domain]
    [BitCodec (Σ q : (MPrimG ℓ Pt + W).Domain, (MPrimG ℓ Pt + W).Range q)]
    {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {tbl : OpQTbl O (unifSpec + (MPrimG ℓ Pt + W))}
    {stbl : SampQTbl I (unifSpec + (MPrimG ℓ Pt + W))}
    {Rt : RestQ (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + W))}
    (B : WireBij (MPrimG ℓ Pt + W) (liftIface (MPrimG ℓ Pt) I tbl stbl Rt))
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u))) :
    @BridgeCompatJ _ _ _ (liftIface (MPrimG ℓ Pt) I tbl stbl Rt)
      B.domCodec B.pairCodec _ _ _ _
      (WireIso.ofBij B) (unifBridge (MPrimG ℓ Pt + W)) :=
  WireIso.ofBij_bridge B (unifBridge (MPrimG ℓ Pt + W))
    (fun u => by
      show _ = simulateQ (TEmbed.mid (MPrimG ℓ Pt) W).impl (I.fwdU u)
      rw [hIU u]; simp [unifBridge, TEmbed.impl, TEmbed.mid])
    (fun _ => rfl)

end Computational.Proofs.WordRAM.Form1.Composition.WireBij
