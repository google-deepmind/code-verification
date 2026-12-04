/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQueryWire  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.LiftCompile  -- proof-setup: allow-public-import

/-!
# Wire isomorphisms from wire bijections (SC2)

Untrusted, proofs only. A `WireBij W J` (SC7′) for an interface `J` over `unifSpec + W` gives:

* `WireBij.domCodec`, `WireBij.pairCodec`: the **pull-back codecs** on the compile wire
  `wireSpec J`. A query `⟨g, x⟩` encodes as the trusted `W`-query `toQ g x`, and a pair
  `⟨⟨g, x⟩, a⟩` encodes as the trusted pair `⟨toQ g x, ansFwd g x a⟩`. Compiling against these
  codecs makes the compile wire bit-identical to the trusted one.
* `WireIso.ofBij`: the wire isomorphism `wireSpec J ≅ W` under the pull-back codecs.
* `WireIso.ofBij_bridge`: per-query compatibility of `wireBridge J` with a trusted bridge `b'`
  whose coin part is `J.fwdU` and whose `W` part is the identity forward. When `J` is
  `withOpQ I Emb tbl stbl`, this is exactly `LiftCompile.BridgeCompat (WireIso.ofBij B) b'`.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec TargetWireBridge)
open _root_.ReductionDsl (Sig Ty Iface)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireBridge)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

namespace Computational.Proofs.WordRAM.Session.WireBijIso

open OracleComp OracleSpec

variable {S : Sig} {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  [BitCodec (Σ q : W.Domain, W.Range q)] {J : Iface S (unifSpec + W)}

/-- Pull-back query codec on the compile wire of `J`. -/
@[expose, reducible] def _root_.Computational.Proofs.ReductionDsl.OpQuery.WireBij.domCodec (B : WireBij W J) :
    BitCodec (Σ g : J.Tag, (J.dom g).denote) where
  encode gx := BitCodec.encode (B.toQ gx.1 gx.2)
  decode bs := (BitCodec.decode (α := W.Domain) bs).map (fun p => (B.ofQ p.1, p.2))

/-- Answer transport along `toQ_ofQ`. -/
@[expose] def _root_.Computational.Proofs.ReductionDsl.OpQuery.WireBij.ansOfQ (B : WireBij W J) (q : W.Domain) (a : W.Range q) :
    (J.cod (B.ofQ q).1).denote :=
  B.ansBack (B.ofQ q).1 (B.ofQ q).2 ((B.toQ_ofQ q).symm ▸ a)

/-- Pull-back query/answer pair codec on the compile wire of `J`. -/
@[expose, reducible] def _root_.Computational.Proofs.ReductionDsl.OpQuery.WireBij.pairCodec (B : WireBij W J) :
    BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q) where
  encode qa := BitCodec.encode
    (⟨B.toQ qa.1.1 qa.1.2, B.ansFwd qa.1.1 qa.1.2 qa.2⟩ : Σ q : W.Domain, W.Range q)
  decode bs := (BitCodec.decode (α := Σ q : W.Domain, W.Range q) bs).map
    (fun p => (⟨B.ofQ p.1.1, B.ansOfQ p.1.1 p.1.2⟩, p.2))

/-- **Wire isomorphism of a wire bijection**, under the pull-back codecs. -/
@[expose] def WireIso.ofBij (B : WireBij W J) :
    @WireIso _ _ (wireSpec J) W B.domCodec B.pairCodec _ _ :=
  @WireIso.mk _ _ (wireSpec J) W B.domCodec B.pairCodec _ _
    (fun q => B.toQ q.1 q.2)
    (fun q a => B.ansBack q.1 q.2 a)
    (fun bs => by
      show _ = Option.map _ (Option.map _ _)
      rw [Option.map_map]
      rcases BitCodec.decode (α := W.Domain) bs with _ | ⟨q, rest⟩
      · rfl
      · simp [B.toQ_ofQ])
    (fun _ => rfl)
    (fun q a => by
      show _ = BitCodec.encode (⟨B.toQ q.1 q.2, B.ansFwd q.1 q.2 (B.ansBack q.1 q.2 a)⟩ :
        Σ q : W.Domain, W.Range q)
      rw [B.fwd_back])

@[simp] theorem WireIso.ofBij_toQ (B : WireBij W J) (q : Σ g : J.Tag, (J.dom g).denote) :
    @WireIso.toQ _ _ (wireSpec J) W B.domCodec B.pairCodec _ _ (WireIso.ofBij B) q =
      B.toQ q.1 q.2 := rfl

@[simp] theorem WireIso.ofBij_ansBack (B : WireBij W J) (q : Σ g : J.Tag, (J.dom g).denote)
    (a : W.Range (B.toQ q.1 q.2)) :
    @WireIso.ansBack _ _ (wireSpec J) W B.domCodec B.pairCodec _ _ (WireIso.ofBij B) q a =
      B.ansBack q.1 q.2 a := rfl

/-- **Bridge compatibility of a wire bijection**: a trusted bridge that forwards coins as `J.fwdU`
and `W`-queries unchanged agrees, along `WireIso.ofBij B`, with `wireBridge J` on every query. -/
theorem WireIso.ofBij_bridge (B : WireBij W J) (b' : TargetWireBridge W (unifSpec + W))
    (hU : ∀ u, b'.fwdUnif u = J.fwdU u)
    (hW : ∀ q, b'.fwdChal q =
      (liftM ((unifSpec + W).query (.inr q)) : OracleComp (unifSpec + W) (W.Range q)))
    (q : (unifSpec + wireSpec J).Domain) :
    simulateQ b'.toQueryImpl (@WireIso.impl _ _ (wireSpec J) W B.domCodec B.pairCodec _ _
      (WireIso.ofBij B) q) = wireBridge J q := by
  rcases q with u | ⟨g, x⟩
  · simp [WireIso.impl, TargetWireBridge.toQueryImpl, wireBridge, hU]
  · simp only [WireIso.impl, simulateQ_map, wireBridge]
    refine Eq.trans ?_ (B.bridge g x).symm
    simp [TargetWireBridge.toQueryImpl, hW]
    rfl

end Computational.Proofs.WordRAM.Session.WireBijIso
