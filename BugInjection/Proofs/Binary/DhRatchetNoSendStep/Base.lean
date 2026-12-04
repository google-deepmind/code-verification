/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.BaseFull
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.BaseScalarsHooks
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.BaseTail
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.BaseCheck0
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.BaseCheck1
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.BaseCheck2
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.BaseCheck3
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.BaseCheck4
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.BaseCheck5
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.BaseCheck6
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.BaseCheck7
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.BaseCheck8
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.BaseCheck9
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.BaseCheck10
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.BaseCheck11
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.BaseCheck12
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.BaseCheck13
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.BaseCheck14
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.BaseCheck15
@[expose] public section
set_option autoImplicit false
namespace Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.Base
open CryptoVerification.BugInjection (mutantCliElfAddrs mutantCliElfImage)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullValidElf elfFullValidElf_of_depth4)
theorem dhSpec_valid : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage BaseFull.dhSpec :=
  elfFullValidElf_of_depth4 BaseScalarsHooks.base_scalars BaseScalarsHooks.base_hooks BaseTail.base_depth4
    BaseCheck0.base_sub0 BaseCheck1.base_sub1 BaseCheck2.base_sub2 BaseCheck3.base_sub3 BaseCheck4.base_sub4
    BaseCheck5.base_sub5 BaseCheck6.base_sub6 BaseCheck7.base_sub7 BaseCheck8.base_sub8 BaseCheck9.base_sub9 BaseCheck10.base_sub10
    BaseCheck11.base_sub11 BaseCheck12.base_sub12 BaseCheck13.base_sub13 BaseCheck14.base_sub14 BaseCheck15.base_sub15 rfl
end Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.Base
