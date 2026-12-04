/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.BaseFull
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.BaseScalarsHooks
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.BaseTail
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.BaseCheck0
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.BaseCheck1
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.BaseCheck2
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.BaseCheck3
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.BaseCheck4
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.BaseCheck5
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.BaseCheck6
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.BaseCheck7
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.BaseCheck8
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.BaseCheck9
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.BaseCheck10
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.BaseCheck11
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.BaseCheck12
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.BaseCheck13
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.BaseCheck14
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.BaseCheck15
@[expose] public section
set_option autoImplicit false
namespace Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.Base
open CryptoVerification.BugInjection (mutantCliElfAddrs mutantCliElfImage)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullValidElf elfFullValidElf_of_depth4)
theorem smSpec_valid : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage BaseFull.smSpec :=
  elfFullValidElf_of_depth4 BaseScalarsHooks.base_scalars BaseScalarsHooks.base_hooks BaseTail.base_depth4
    BaseCheck0.base_sub0 BaseCheck1.base_sub1 BaseCheck2.base_sub2 BaseCheck3.base_sub3 BaseCheck4.base_sub4
    BaseCheck5.base_sub5 BaseCheck6.base_sub6 BaseCheck7.base_sub7 BaseCheck8.base_sub8 BaseCheck9.base_sub9 BaseCheck10.base_sub10
    BaseCheck11.base_sub11 BaseCheck12.base_sub12 BaseCheck13.base_sub13 BaseCheck14.base_sub14 BaseCheck15.base_sub15 rfl
end Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.Base
