/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import DY.Trace.Basic
import DY.Trace.Monad
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Bytes.AttackerKnowledge
import DY.EquationalTheory.Literal
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import DY.EquationalTheory.Sign
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.X25519
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
public import Symbolic.Specifications.Refinement.Concretization
public import Symbolic.Proofs.Swarm.CREF.GammaBridge -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import Symbolic.Proofs.Swarm.SharedLowHelpers

/-!
# Symbolic Truncation Shape Inversion

Unfolds `(gamma' interpretation S g t).shape` across all composed `DY.BytesF` constructors and
proves that `Trunc.trunc8` is the unique term constructor producing a `Trunc8`-headed shape.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Symbolic.Swarm.CREF.TR.RecvDecStep

cref_open
open DY.Literal
open CryptoProofLib.Refinement (ExternInterpretation)

section SubFuns
variable (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
instance subRandomTr' : DY.Bytes.SubFunction (concretizeRandom g) (concretizeAll interpretation S g) := inferInstance
instance subLit0Tr' : DY.Bytes.SubFunction concretizeLit (concretizeAll interpretation S g) := inferInstance
instance subConcat0Tr' : DY.Bytes.SubFunction concretizeConcat (concretizeAll interpretation S g) := inferInstance
instance subDhPkTr' : DY.Bytes.SubFunction (concretizeDhPk interpretation) (concretizeAll interpretation S g) := inferInstance
instance subDhTr' : DY.Bytes.SubFunction (concretizeDh interpretation) (concretizeAll interpretation S g) := inferInstance
instance subKdf0Tr' : DY.Bytes.SubFunction (concretizeKdf interpretation) (concretizeAll interpretation S g) := inferInstance
instance subSym0Tr' : DY.Bytes.SubFunction (concretizeSym interpretation) (concretizeAll interpretation S g) := inferInstance
instance subTrunc0Tr' : DY.Bytes.SubFunction concretizeTrunc (concretizeAll interpretation S g) := inferInstance
instance subVariant0Tr' : DY.Bytes.SubFunction (concretizeVariant interpretation) (concretizeAll interpretation S g) := inferInstance
instance subSpqrInitTr' : DY.Bytes.SubFunction (concretizeSpqrInit S) (concretizeAll interpretation S g) := inferInstance
instance subSpqrSendStateTr' : DY.Bytes.SubFunction (concretizeSpqrSendState S) (concretizeAll interpretation S g) := inferInstance
instance subSpqrSendKeyTr' : DY.Bytes.SubFunction (concretizeSpqrSendKey S) (concretizeAll interpretation S g) := inferInstance
instance subSpqrSendMsgTr' : DY.Bytes.SubFunction (concretizeSpqrSendMsg S) (concretizeAll interpretation S g) := inferInstance
instance subSpqrRecvStateTr' : DY.Bytes.SubFunction (concretizeSpqrRecvState S) (concretizeAll interpretation S g) := inferInstance
instance subSpqrRecvKeyTr' : DY.Bytes.SubFunction (concretizeSpqrRecvKey S) (concretizeAll interpretation S g) := inferInstance
instance subSpqrChainKeyTr' : DY.Bytes.SubFunction (concretizeSpqrChainKey S) (concretizeAll interpretation S g) := inferInstance
instance subTrWire0Tr' : DY.Bytes.SubFunction (concretizeTrWire g) (concretizeAll interpretation S g) := inferInstance
instance subKemPkTr' : DY.Bytes.SubFunction (concretizeKemPk S) (concretizeAll interpretation S g) := inferInstance
instance subKemEncapTr' : DY.Bytes.SubFunction (concretizeKemEncap interpretation) (concretizeAll interpretation S g) := inferInstance
instance subKemSS_Tr' : DY.Bytes.SubFunction (concretizeKemSS interpretation S) (concretizeAll interpretation S g) := inferInstance
instance subKemRejTr' : DY.Bytes.SubFunction (concretizeKemRej S) (concretizeAll interpretation S g) := inferInstance
instance subVkTr' : DY.Bytes.SubFunction (concretizeVk S) (concretizeAll interpretation S g) := inferInstance
instance subSignTr' : DY.Bytes.SubFunction (concretizeSign S) (concretizeAll interpretation S g) := inferInstance
end SubFuns

theorem shape_trunc8_tr (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (x : DY.Bytes) :
    (gamma' interpretation S g (Trunc.trunc8 x)).shape = Trunc.trunc8 (gamma' interpretation S g x).shape := by
  show (gamma' interpretation S g (({ input := x } : DY.Trunc.Trunc8.SubF DY.Bytes).pack)).shape = _
  unfold gamma'
  rw [DY.Bytes.rec_eq concretizeTrunc (concretizeAll interpretation S g)]
  rfl

theorem shape_kdfExtract_tr (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (s i : DY.Bytes) :
    (gamma' interpretation S g (KdfExtract.kdfExtract s i)).shape =
      KdfExtract.kdfExtract (gamma' interpretation S g s).shape (gamma' interpretation S g i).shape := by
  show (gamma' interpretation S g (({ salt := s, ikm := i } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack)).shape = _
  unfold gamma'
  rw [DY.Bytes.rec_eq (concretizeKdf interpretation) (concretizeAll interpretation S g)]
  rfl

theorem shape_concat_tr (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (l r : DY.Bytes) :
    (gamma' interpretation S g (Concat.concat l r)).shape =
      Concat.concat (gamma' interpretation S g l).shape (gamma' interpretation S g r).shape := by
  show (gamma' interpretation S g (({ lhs := l, rhs := r } : DY.Concat.Concat.SubF DY.Bytes).pack)).shape = _
  unfold gamma'
  rw [DY.Bytes.rec_eq concretizeConcat (concretizeAll interpretation S g)]
  rfl

theorem shape_trWireMsg_tr (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (v : UInt8) (rk : DY.Bytes) (c pc : UInt32) (ct pq : DY.Bytes) (ev : DY.TrWire.EncodingVariation) :
    (gamma' interpretation S g (DY.TrWire.trWireMsg v rk c pc ct pq ev)).shape = DY.TrWire.trWireMsg v
        (gamma' interpretation S g rk).shape
        c
        pc
        (gamma' interpretation S g ct).shape
        (gamma' interpretation S g pq).shape
        { ev with fields := .extra 6 (.bytes (g.addr (DY.TrWire.trWireMsg v rk c pc ct pq ev))) 0 0 :: ev.fields } := by
  show (gamma' interpretation S g ((⟨v, rk, c, pc, ct, pq, ev⟩ : DY.TrWire.TrWireMsg.SubF DY.Bytes).pack)).shape = _
  unfold gamma'
  rw [DY.Bytes.rec_eq (concretizeTrWire g) (concretizeAll interpretation S g)]
  rfl

/-- Across all functor families of `DY.Libsignal.Composed.BytesF`, `Trunc.trunc8` is the unique
constructor whose concretized `.shape` has a `Trunc8` head. -/
theorem view?_trunc8_shape_eq_some_iff (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (u : DY.Bytes) (sh_inp : DY.Bytes) :
    DY.Bytes.view? (gamma' interpretation S g u).shape DY.Trunc.Trunc8.SubF = some { input := sh_inp } ↔
    ∃ inp : DY.Bytes, u = Trunc.trunc8 inp ∧ (gamma' interpretation S g inp).shape = sh_inp :=
  ⟨Symbolic.Swarm.CREF.gamma'_view?_trunc8_shape_inv interpretation S g u sh_inp, by
    rintro ⟨inp, rfl, rfl⟩
    rw [shape_trunc8_tr]
    exact DY.BytesView.view_pack (SubF := DY.Trunc.Trunc8.SubF) _⟩

end Symbolic.Swarm.CREF.TR.RecvDecStep
