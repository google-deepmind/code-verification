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

Proves exact two-sided `WireBij` bijections for both multi-session composition target interfaces in
`TargetCodecs.lean`:

* `e2eKeyIndWireBij S ℓ Pt : WireBij (SignalPqxdh.keyIndSpec S) (e2eKeyIndTargetIface S ℓ Pt)`
  (1-stage `kindRed` target);
* `e2eSessionWireBij ℓ Pt : WireBij (SessG ℓ) (e2eSessionTargetIface ℓ Pt)`
  (2-stage `prefixRed k` target);
* `bridgeCompatJ_ofBij_unifBridge`, `bridgeCompatJ_kindWire`, `bridgeCompatJ_prefixWire₁`,
  `bridgeCompatJ_prefixWire₂`: compatibility (`BridgeCompatJ`) of `WireIso.ofBij B` with the
  trusted `kindWire` / `prefixWire` bridges for any lifted wire bijection `B`.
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
open CryptoVerification.E2E.RAM (MPrimG SessG kindWire prefixWire)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl RestQ TEmbed withOpQ Iface.addRest
  liftIface WireBij)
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

@[simp] theorem keyIndQenc_keyIndQdec {S : SignalPqxdh.Setup} :
    ∀ x : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote,
      keyIndQenc (ℓ := ℓ) (Pt := Pt) (keyIndQdec (ℓ := ℓ) (Pt := Pt) x) = x
  | .inl _ => rfl
  | .inr (.inl _) => rfl
  | .inr (.inr (.inl (_, _))) => rfl
  | .inr (.inr (.inr (.inl (_, (_, _))))) => rfl
  | .inr (.inr (.inr (.inr (.inl (_, (_, b)))))) => by simp [keyIndQdec, keyIndQenc]
  | .inr (.inr (.inr (.inr (.inr (.inl (_, (_, b))))))) => by simp [keyIndQdec, keyIndQenc]
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (_, (_, (_, h))))))))) => by
    simp [keyIndQdec, keyIndQenc]
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (_, (_, (_, h)))))))))) => by
    simp [keyIndQdec, keyIndQenc]
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl sid)))))))) => by
    simp [keyIndQdec, keyIndQenc]
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))))) => rfl
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))) => rfl
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl sid))))))))))) => by
    simp [keyIndQdec, keyIndQenc]
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))))))))) =>
    rfl
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (_, _))))))))))))) =>
    rfl

@[simp] theorem keyIndRdec_keyIndRenc (r : SignalPqxdh.KeyIndResponse) :
    keyIndRdec (ℓ := ℓ) (Pt := Pt) (keyIndRenc (ℓ := ℓ) (Pt := Pt) r) = r := by
  cases r <;> simp [keyIndRenc, keyIndRdec]

@[simp] theorem keyIndRenc_keyIndRdec :
    ∀ y : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote,
      keyIndRenc (ℓ := ℓ) (Pt := Pt) (keyIndRdec (ℓ := ℓ) (Pt := Pt) y) = y
  | .inl () => rfl
  | .inr (.inl (_, _)) => rfl
  | .inr (.inr (.inl _)) => rfl
  | .inr (.inr (.inr (.inl (_, _)))) => rfl
  | .inr (.inr (.inr (.inr (.inl b)))) => by simp [keyIndRdec, keyIndRenc]
  | .inr (.inr (.inr (.inr (.inr (.inl h))))) => by simp [keyIndRdec, keyIndRenc]
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (dk, h))))))) => by simp [keyIndRdec, keyIndRenc]
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) => rfl
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) => by
    simp [keyIndRdec, keyIndRenc]
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (_, (_, (_, _)))))))))))) => rfl
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _))))))))) => rfl

/-- **Exact wire bijection for `e2eKeyIndTargetIface S ℓ Pt` onto `SignalPqxdh.keyIndSpec S`.** -/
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

theorem e2eKeyIndTargetIface_fwdU (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) (u : ℕ) :
    (e2eKeyIndTargetIface S ℓ Pt).fwdU u =
      (liftM ((unifSpec + SignalPqxdh.keyIndSpec S).query (.inl u)) :
        OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) (unifSpec.Range u)) := rfl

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
  | .inl () => rfl
  | .inr (_, (_, _)) => rfl

/-- Query map of `e2eSessionTargetIface ℓ Pt` onto `SessG ℓ`. -/
@[expose] def e2eSessionToQ (ℓ : ℕ) (Pt : Type) :
    (g : E2ESessionTag) → ((e2eSessionTargetIface ℓ Pt).dom g).denote → (SessG ℓ).Domain
  | .tr, (p, (m, r)) => .inl (.inl (.inl (.inl (boolToParty p, m, r))))
  | .ch, (p, (m0, (m1, r))) => .inl (.inl (.inl (.inr (boolToParty p, m0, m1, r))))
  | .dl, (p, c) => .inl (.inl (.inr (boolToParty p, c)))
  | .ij, (p, c) => .inl (.inr (boolToParty p, c))
  | .cr, p => .inr (boolToParty p)

/-- Inverse query map of `e2eSessionToQ`. -/
@[expose] def e2eSessionOfQ (ℓ : ℕ) (Pt : Type) :
    (SessG ℓ).Domain → Σ g : E2ESessionTag, ((e2eSessionTargetIface ℓ Pt).dom g).denote
  | .inl (.inl (.inl (.inl (p, m, r)))) => ⟨.tr, (partyToBool p, (m, r))⟩
  | .inl (.inl (.inl (.inr (p, m0, m1, r)))) => ⟨.ch, (partyToBool p, (m0, (m1, r)))⟩
  | .inl (.inl (.inr (p, c))) => ⟨.dl, (partyToBool p, c)⟩
  | .inl (.inr (p, c)) => ⟨.ij, (partyToBool p, c)⟩
  | .inr p => ⟨.cr, partyToBool p⟩

/-- Answer decoder of `e2eSessionTargetIface ℓ Pt`. -/
@[expose] def e2eSessionAnsBack (ℓ : ℕ) (Pt : Type) :
    (g : E2ESessionTag) → (x : ((e2eSessionTargetIface ℓ Pt).dom g).denote) →
      (SessG ℓ).Range (e2eSessionToQ ℓ Pt g x) → ((e2eSessionTargetIface ℓ Pt).cod g).denote
  | .tr, _, r => r
  | .ch, _, r => r
  | .dl, _, r => r.map (recvResultEnc (ℓ := ℓ) (Pt := Pt))
  | .ij, _, r => r.map (recvResultEnc (ℓ := ℓ) (Pt := Pt))
  | .cr, _, r => r

/-- Answer encoder (inverse of `e2eSessionAnsBack`). -/
@[expose] def e2eSessionAnsFwd (ℓ : ℕ) (Pt : Type) :
    (g : E2ESessionTag) → (x : ((e2eSessionTargetIface ℓ Pt).dom g).denote) →
      ((e2eSessionTargetIface ℓ Pt).cod g).denote → (SessG ℓ).Range (e2eSessionToQ ℓ Pt g x)
  | .tr, _, b => b
  | .ch, _, b => b
  | .dl, _, b => b.map (recvResultDec (ℓ := ℓ) (Pt := Pt))
  | .ij, _, b => b.map (recvResultDec (ℓ := ℓ) (Pt := Pt))
  | .cr, _, b => b

/-- **Exact wire bijection for `e2eSessionTargetIface ℓ Pt` onto `SessG ℓ`.** -/
@[expose] def e2eSessionWireBij (ℓ : ℕ) (Pt : Type) :
    WireBij (SessG ℓ) (e2eSessionTargetIface ℓ Pt) where
  toQ := e2eSessionToQ ℓ Pt
  enc_eq g x := by cases g <;> rfl
  ofQ := e2eSessionOfQ ℓ Pt
  ofQ_toQ
    | .tr, (p, (_, _)) => by simp [e2eSessionToQ, e2eSessionOfQ]
    | .ch, (p, (_, (_, _))) => by simp [e2eSessionToQ, e2eSessionOfQ]
    | .dl, (p, _) => by simp [e2eSessionToQ, e2eSessionOfQ]
    | .ij, (p, _) => by simp [e2eSessionToQ, e2eSessionOfQ]
    | .cr, p => by simp [e2eSessionToQ, e2eSessionOfQ]
  toQ_ofQ
    | .inl (.inl (.inl (.inl (p, _, _)))) => by simp [e2eSessionToQ, e2eSessionOfQ]
    | .inl (.inl (.inl (.inr (p, _, _, _)))) => by simp [e2eSessionToQ, e2eSessionOfQ]
    | .inl (.inl (.inr (p, _))) => by simp [e2eSessionToQ, e2eSessionOfQ]
    | .inl (.inr (p, _)) => by simp [e2eSessionToQ, e2eSessionOfQ]
    | .inr p => by simp [e2eSessionToQ, e2eSessionOfQ]
  ansBack := e2eSessionAnsBack ℓ Pt
  dec_heq g _ := by cases g <;> exact HEq.rfl
  ansFwd := e2eSessionAnsFwd ℓ Pt
  back_fwd
    | .tr, _, _ => rfl
    | .ch, _, _ => rfl
    | .dl, _, b => by cases b <;> simp [e2eSessionAnsBack, e2eSessionAnsFwd]
    | .ij, _, b => by cases b <;> simp [e2eSessionAnsBack, e2eSessionAnsFwd]
    | .cr, _, _ => rfl
  fwd_back
    | .tr, _, _ => rfl
    | .ch, _, _ => rfl
    | .dl, _, a => by cases a <;> simp [e2eSessionAnsBack, e2eSessionAnsFwd] <;> rfl
    | .ij, _, a => by cases a <;> simp [e2eSessionAnsBack, e2eSessionAnsFwd] <;> rfl
    | .cr, _, _ => rfl

theorem e2eSessionTargetIface_fwdU (ℓ : ℕ) (Pt : Type) (u : ℕ) :
    (e2eSessionTargetIface ℓ Pt).fwdU u =
      (liftM ((unifSpec + SessG ℓ).query (.inl u)) :
        OracleComp (unifSpec + SessG ℓ) (unifSpec.Range u)) := rfl

end Session

/-! ## 3. Bridge compatibility with `unifBridge`, `kindWire`, and `prefixWire` -/

section Bridge

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

omit [BitCodec Pt] in
/-- **Generic bridge compatibility** of `WireIso.ofBij B` with `unifBridge (MPrimG ℓ Pt + W)` for
any lifted interface `liftIface (MPrimG ℓ Pt) I tbl stbl Rt` whose base interface `I` forwards
coins verbatim. -/
theorem bridgeCompatJ_ofBij_unifBridge {ιW : Type} {W : OracleSpec ιW}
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
      rw [hIU u]
      simp [unifBridge, TEmbed.impl, TEmbed.mid])
    (fun _ => rfl)

/-- **`BridgeCompatJ` for `(kindWire S ℓ Pt).bridge`** along any wire bijection onto
`MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S`. -/
theorem bridgeCompatJ_kindWire (S : SignalPqxdh.Setup)
    {O : Ops (atomicSig ℓ Pt)}
    {tbl : OpQTbl O (unifSpec + (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S))}
    {stbl : SampQTbl (e2eKeyIndTargetIface S ℓ Pt)
      (unifSpec + (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S))}
    {Rt : RestQ (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S))}
    (B : WireBij (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S)
      (liftIface (MPrimG ℓ Pt) (e2eKeyIndTargetIface S ℓ Pt) tbl stbl Rt)) :
    @BridgeCompatJ _ _ _
      (liftIface (MPrimG ℓ Pt) (e2eKeyIndTargetIface S ℓ Pt) tbl stbl Rt)
      B.domCodec B.pairCodec _ _ _ _
      (WireIso.ofBij B) (kindWire S ℓ Pt).bridge :=
  bridgeCompatJ_ofBij_unifBridge B (e2eKeyIndTargetIface_fwdU S ℓ Pt)

/-- **`BridgeCompatJ` for `(prefixWire S ℓ Pt).bridge₁`** along any wire bijection onto
`MPrimG ℓ Pt + SessG ℓ`. -/
theorem bridgeCompatJ_prefixWire₁ (S : SignalPqxdh.Setup)
    {O : Ops (atomicSig ℓ Pt)}
    {tbl : OpQTbl O (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    {stbl : SampQTbl (e2eSessionTargetIface ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    {Rt : RestQ (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (B : WireBij (MPrimG ℓ Pt + SessG ℓ)
      (liftIface (MPrimG ℓ Pt) (e2eSessionTargetIface ℓ Pt) tbl stbl Rt)) :
    @BridgeCompatJ _ _ _
      (liftIface (MPrimG ℓ Pt) (e2eSessionTargetIface ℓ Pt) tbl stbl Rt)
      B.domCodec B.pairCodec _ _ _ _
      (WireIso.ofBij B) (prefixWire S ℓ Pt).bridge₁ :=
  bridgeCompatJ_ofBij_unifBridge B (e2eSessionTargetIface_fwdU ℓ Pt)

/-- **`BridgeCompatJ` for `(prefixWire S ℓ Pt).bridge₂`** along any wire bijection onto
`MPrimG ℓ Pt + SessG ℓ`. -/
theorem bridgeCompatJ_prefixWire₂ (S : SignalPqxdh.Setup)
    {O : Ops (atomicSig ℓ Pt)}
    {tbl : OpQTbl O (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    {stbl : SampQTbl (e2eSessionTargetIface ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    {Rt : RestQ (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (B : WireBij (MPrimG ℓ Pt + SessG ℓ)
      (liftIface (MPrimG ℓ Pt) (e2eSessionTargetIface ℓ Pt) tbl stbl Rt)) :
    @BridgeCompatJ _ _ _
      (liftIface (MPrimG ℓ Pt) (e2eSessionTargetIface ℓ Pt) tbl stbl Rt)
      B.domCodec B.pairCodec _ _ _ _
      (WireIso.ofBij B) (prefixWire S ℓ Pt).bridge₂ :=
  bridgeCompatJ_ofBij_unifBridge B (e2eSessionTargetIface_fwdU ℓ Pt)

end Bridge

end Computational.Proofs.WordRAM.Form1.Composition.WireBij
