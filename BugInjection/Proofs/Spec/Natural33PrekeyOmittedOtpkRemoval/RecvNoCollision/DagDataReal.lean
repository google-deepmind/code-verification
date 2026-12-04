/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.DagData
public import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision.DagDefsReal

/-!
# Real-Primitive Certified DAG Bytes for `N33PrekeyOmittedOtpkRemovalCli` (`DagDataReal.lean`)

Extends `DagData.dagBytes` (`0..169`, which are definitionally equal to `dagBytesReal` on all 170
executed nodes) with real SHA-256 values on the 30 untaken trial-row nodes `170..199`
(`trow2_zero`, `trow5_zero`, `trow5_s0`), and proves `dag_real_nodes_ok`,
`dag_real_no_collision`, and `dag_real_no_ai_0100`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision.DagDataReal

open DY.Libsignal (HwBytes)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (bytesToNat)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefs
  (bytesBucketIdx bucketNoCollision bucketNoCollision_sound endsWith0100 dag_no_ai_0100_of_all)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagData
  (BinTree dagSize dagOp dagBytes)
open Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision.DagDefsReal
  (dagNodeRealFullOk)

def dagBytesTailTree : BinTree HwBytes :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf ([0xda#8, 0x1b#8, 0x16#8, 0xb6#8, 0xe9#8, 0x16#8, 0x8c#8, 0x7a#8, 0x3e#8, 0x8b#8, 0x0c#8, 0xbf#8, 0x1e#8, 0x85#8, 0xa9#8, 0x8d#8, 0x0d#8, 0x2e#8, 0x27#8, 0x20#8, 0x56#8, 0xf3#8, 0xb3#8, 0x7d#8, 0xb0#8, 0x2e#8, 0x6c#8, 0x68#8, 0x3c#8, 0xdd#8, 0x31#8, 0xba#8]))
            (.leaf ([0x05#8, 0xf7#8, 0x6d#8, 0x50#8, 0xf3#8, 0x76#8, 0x88#8, 0x2c#8, 0x6f#8, 0xfb#8, 0xad#8, 0xce#8, 0x58#8, 0x4c#8, 0x24#8, 0x28#8, 0xaa#8, 0x82#8, 0xe8#8, 0x85#8, 0xe5#8, 0x15#8, 0xb5#8, 0x32#8, 0xc0#8, 0xb0#8, 0x48#8, 0x03#8, 0xff#8, 0x8b#8, 0xac#8, 0x7f#8, 0x62#8, 0x44#8, 0x0a#8, 0x21#8, 0x05#8, 0x23#8, 0x59#8, 0x0e#8, 0xf1#8, 0x7c#8, 0x3f#8, 0xa9#8, 0x25#8, 0x06#8, 0x63#8, 0xa3#8, 0x3d#8, 0xb8#8, 0xc4#8, 0x6c#8, 0xb6#8, 0x4a#8, 0xed#8, 0xf2#8, 0xb7#8, 0x20#8, 0xae#8, 0x12#8, 0x8c#8, 0x15#8, 0x3b#8, 0x71#8, 0xbe#8, 0x7d#8, 0x96#8, 0x9d#8, 0x24#8, 0x10#8, 0x00#8, 0x18#8, 0x00#8, 0x22#8, 0x10#8, 0xc0#8, 0xd8#8, 0xc3#8, 0xaf#8, 0x71#8, 0x69#8, 0xe6#8, 0xa5#8, 0xe2#8, 0xe6#8, 0xaa#8, 0xd3#8, 0x9a#8, 0xbf#8, 0x4b#8, 0x5b#8, 0x2a#8, 0x25#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x00#8, 0x86#8, 0x58#8, 0x5a#8, 0x4c#8, 0x2f#8, 0x55#8, 0xa4#8, 0xa2#8, 0xd5#8, 0x8a#8, 0xee#8, 0x56#8, 0xab#8, 0x52#8, 0xdc#8, 0x37#8, 0x85#8, 0x62#8, 0x8f#8, 0xa4#8, 0x48#8, 0xe6#8, 0x34#8, 0xe4#8, 0x78#8, 0xc8#8, 0xdc#8, 0x86#8, 0x6a#8, 0xdf#8, 0x8c#8, 0x96#8, 0x32#8, 0x24#8, 0x00#8, 0x8a#8, 0x6f#8, 0x1c#8, 0x2e#8, 0x3b#8, 0x4d#8, 0x4e#8, 0x5f#8, 0x9a#8, 0x0b#8, 0x1c#8, 0x2d#8, 0x3e#8, 0x4f#8, 0x5a#8, 0x6b#8, 0x01#8, 0x00#8, 0x5d#8, 0x3e#8, 0x2f#8, 0x10#8, 0x7a#8, 0x8b#8, 0x4c#8, 0x9d#8, 0x8e#8, 0x0f#8, 0xa1#8, 0xb2#8, 0xc3#8, 0xd4#8, 0xe5#8, 0xf6#8, 0x01#8])))
          (.branch
            (.leaf ([0xd0#8, 0x61#8, 0xf8#8, 0xfd#8, 0x8f#8, 0xde#8, 0x2a#8, 0x35#8, 0xec#8, 0x28#8, 0x7d#8, 0x38#8, 0xeb#8, 0x00#8, 0x21#8, 0x45#8, 0x6a#8, 0xe6#8, 0x14#8, 0x2a#8, 0xc7#8, 0x2d#8, 0x59#8, 0x9c#8, 0x38#8, 0xd9#8, 0x9d#8, 0x8d#8, 0xa3#8, 0x0a#8, 0x2d#8, 0x03#8]))
            (.leaf ([0x83#8, 0x54#8, 0x7d#8, 0x0e#8, 0x0b#8, 0x34#8, 0x5b#8, 0x26#8, 0x9a#8, 0x2f#8, 0xa1#8, 0x69#8, 0x19#8, 0xba#8, 0x48#8, 0x5a#8, 0x3f#8, 0xa6#8, 0x1d#8, 0x47#8, 0x06#8, 0xff#8, 0x18#8, 0xf6#8, 0x65#8, 0x8c#8, 0x33#8, 0xb4#8, 0x47#8, 0x4c#8, 0x12#8, 0xc1#8, 0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x4d#8, 0x65#8, 0x73#8, 0x73#8, 0x61#8, 0x67#8, 0x65#8, 0x4b#8, 0x65#8, 0x79#8, 0x73#8, 0x03#8]))))
        (.branch
          (.branch
            (.leaf ([0x63#8, 0xb4#8, 0xfa#8, 0xab#8, 0xe8#8, 0x1b#8, 0x65#8, 0x8b#8, 0xc1#8, 0x2e#8, 0xcb#8, 0x18#8, 0x83#8, 0x4b#8, 0x4b#8, 0x67#8, 0xcc#8, 0x76#8, 0x40#8, 0xa0#8, 0x0e#8, 0xb6#8, 0x0d#8, 0x16#8, 0x5d#8, 0x62#8, 0x3e#8, 0xee#8, 0x02#8, 0x59#8, 0xd3#8, 0x64#8, 0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x4d#8, 0x65#8, 0x73#8, 0x73#8, 0x61#8, 0x67#8, 0x65#8, 0x4b#8, 0x65#8, 0x79#8, 0x73#8, 0x03#8]))
            (.leaf ([0xfc#8, 0x1d#8, 0xd7#8, 0x4f#8, 0x37#8, 0x6e#8, 0x04#8, 0x84#8, 0x30#8, 0x76#8, 0x14#8, 0xe5#8, 0xd6#8, 0x6f#8, 0x2a#8, 0x39#8, 0x7e#8, 0x64#8, 0x0a#8, 0x35#8, 0xc8#8, 0x78#8, 0xa8#8, 0x79#8, 0x48#8, 0x66#8, 0x5c#8, 0x2b#8, 0xc8#8, 0x79#8, 0x23#8, 0x84#8])))
          (.branch
            (.leaf ([0x2f#8, 0x48#8, 0xb4#8, 0x4d#8, 0xe5#8, 0x90#8, 0xce#8, 0x41#8, 0xaa#8, 0xb6#8, 0xb1#8, 0x84#8, 0x59#8, 0x92#8, 0x86#8, 0xbc#8, 0xdf#8, 0x53#8, 0x4c#8, 0xf7#8, 0x60#8, 0xb9#8, 0x82#8, 0x3f#8, 0x25#8, 0xfc#8, 0xe5#8, 0x9b#8, 0xfe#8, 0x1e#8, 0xdd#8, 0x43#8, 0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x4d#8, 0x65#8, 0x73#8, 0x73#8, 0x61#8, 0x67#8, 0x65#8, 0x4b#8, 0x65#8, 0x79#8, 0x73#8, 0x02#8]))
            (.leaf ([0xfb#8, 0xd3#8, 0xbe#8, 0x1d#8, 0xee#8, 0x33#8, 0xd7#8, 0xe3#8, 0x49#8, 0x68#8, 0x2b#8, 0xf7#8, 0x40#8, 0x49#8, 0x9e#8, 0x72#8, 0x94#8, 0x4f#8, 0x4d#8, 0x6c#8, 0x13#8, 0xab#8, 0x19#8, 0xfe#8, 0x05#8, 0x54#8, 0xf5#8, 0x0b#8, 0x62#8, 0xbd#8, 0x93#8, 0x91#8])))))
      (.branch
        (.branch
          (.branch
            (.leaf ([0x20#8, 0x8f#8, 0x71#8, 0xe9#8, 0xf4#8, 0xa5#8, 0x64#8, 0x57#8, 0xe2#8, 0xad#8, 0x1b#8, 0x4f#8, 0x9d#8, 0xb8#8, 0xb0#8, 0x15#8, 0x96#8, 0xa7#8, 0xb0#8, 0x80#8, 0xa8#8, 0xaa#8, 0xaa#8, 0x42#8, 0x7f#8, 0xb0#8, 0x69#8, 0x9a#8, 0xbc#8, 0x11#8, 0x57#8, 0xee#8, 0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x4d#8, 0x65#8, 0x73#8, 0x73#8, 0x61#8, 0x67#8, 0x65#8, 0x4b#8, 0x65#8, 0x79#8, 0x73#8, 0x02#8]))
            (.leaf ([0x8e#8, 0x2c#8, 0xfc#8, 0x3a#8, 0x55#8, 0xa2#8, 0x71#8, 0xf6#8, 0x70#8, 0x74#8, 0xea#8, 0x51#8, 0x3d#8, 0x00#8, 0x84#8, 0xee#8, 0x3c#8, 0x11#8, 0x0f#8, 0x79#8, 0xe2#8, 0x51#8, 0x60#8, 0xe4#8, 0x14#8, 0x1e#8, 0x2a#8, 0x56#8, 0xd8#8, 0x83#8, 0x1d#8, 0xd1#8])))
          (.branch
            (.leaf ([0xc2#8, 0x07#8, 0xd2#8, 0x26#8, 0x9e#8, 0x52#8, 0x39#8, 0x8d#8, 0x9f#8, 0xcd#8, 0xe5#8, 0xc5#8, 0x7e#8, 0x5d#8, 0x14#8, 0x4b#8, 0x5e#8, 0xfa#8, 0x09#8, 0x80#8, 0x27#8, 0x87#8, 0x92#8, 0x8b#8, 0xe6#8, 0xed#8, 0x8c#8, 0x2e#8, 0x56#8, 0xdd#8, 0x5f#8, 0x45#8]))
            (.leaf ([0x05#8, 0xf7#8, 0x6d#8, 0x50#8, 0xf3#8, 0x76#8, 0x88#8, 0x2c#8, 0x6f#8, 0xfb#8, 0xad#8, 0xce#8, 0x58#8, 0x4c#8, 0x24#8, 0x28#8, 0xaa#8, 0x82#8, 0xe8#8, 0x85#8, 0xe5#8, 0x15#8, 0xb5#8, 0x32#8, 0xc0#8, 0xb0#8, 0x48#8, 0x03#8, 0xff#8, 0x8b#8, 0xac#8, 0x7f#8, 0x62#8, 0x44#8, 0x0a#8, 0x21#8, 0x05#8, 0x23#8, 0x59#8, 0x0e#8, 0xf1#8, 0x7c#8, 0x3f#8, 0xa9#8, 0x25#8, 0x06#8, 0x63#8, 0xa3#8, 0x3d#8, 0xb8#8, 0xc4#8, 0x6c#8, 0xb6#8, 0x4a#8, 0xed#8, 0xf2#8, 0xb7#8, 0x20#8, 0xae#8, 0x12#8, 0x8c#8, 0x15#8, 0x3b#8, 0x71#8, 0xbe#8, 0x7d#8, 0x96#8, 0x9d#8, 0x24#8, 0x10#8, 0x00#8, 0x18#8, 0x00#8, 0x22#8, 0x10#8, 0xc0#8, 0xd8#8, 0xc3#8, 0xaf#8, 0x71#8, 0x69#8, 0xe6#8, 0xa5#8, 0xe2#8, 0xe6#8, 0xaa#8, 0xd3#8, 0x9a#8, 0xbf#8, 0x4b#8, 0x5b#8, 0x2a#8, 0x25#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x00#8, 0x86#8, 0x58#8, 0x5a#8, 0x4c#8, 0x2f#8, 0x55#8, 0xa4#8, 0xa2#8, 0xd5#8, 0x8a#8, 0xee#8, 0x56#8, 0xab#8, 0x52#8, 0xdc#8, 0x37#8, 0x85#8, 0x62#8, 0x8f#8, 0xa4#8, 0x48#8, 0xe6#8, 0x34#8, 0xe4#8, 0x78#8, 0xc8#8, 0xdc#8, 0x86#8, 0x6a#8, 0xdf#8, 0x8c#8, 0x96#8, 0x32#8, 0x24#8, 0x00#8, 0x8a#8, 0x6f#8, 0x1c#8, 0x2e#8, 0x3b#8, 0x4d#8, 0x4e#8, 0x5f#8, 0x9a#8, 0x0b#8, 0x1c#8, 0x2d#8, 0x3e#8, 0x4f#8, 0x5a#8, 0x6b#8, 0x01#8, 0x00#8, 0x5d#8, 0x3e#8, 0x2f#8, 0x10#8, 0x7a#8, 0x8b#8, 0x4c#8, 0x9d#8, 0x8e#8, 0x0f#8, 0xa1#8, 0xb2#8, 0xc3#8, 0xd4#8, 0xe5#8, 0xf6#8, 0x01#8]))))
        (.branch
          (.branch
            (.leaf ([0x05#8, 0xf7#8, 0x6d#8, 0x50#8, 0xf3#8, 0x76#8, 0x88#8, 0x2c#8, 0x6f#8, 0xfb#8, 0xad#8, 0xce#8, 0x58#8, 0x4c#8, 0x24#8, 0x28#8, 0xaa#8, 0x82#8, 0xe8#8, 0x85#8, 0xe5#8, 0x15#8, 0xb5#8, 0x32#8, 0xc0#8, 0xb0#8, 0x48#8, 0x03#8, 0xff#8, 0x8b#8, 0xac#8, 0x7f#8, 0x62#8, 0x44#8, 0x0a#8, 0x21#8, 0x05#8, 0x5b#8, 0xfc#8, 0x85#8, 0xa3#8, 0xb0#8, 0x8f#8, 0x59#8, 0x13#8, 0x72#8, 0x40#8, 0xd4#8, 0x2f#8, 0xa1#8, 0x30#8, 0x80#8, 0x96#8, 0xa3#8, 0x73#8, 0x10#8, 0xc8#8, 0x6b#8, 0x3a#8, 0xe2#8, 0xbc#8, 0x82#8, 0x0d#8, 0x6f#8, 0x0a#8, 0x37#8, 0xbf#8, 0xd3#8, 0x3f#8, 0x10#8, 0x00#8, 0x18#8, 0x00#8, 0x22#8, 0x10#8, 0xfa#8, 0xac#8, 0x14#8, 0x17#8, 0x85#8, 0x07#8, 0xff#8, 0xe2#8, 0x71#8, 0xa3#8, 0x85#8, 0x9f#8, 0x04#8, 0xc6#8, 0xf0#8, 0x5d#8, 0x2a#8, 0x25#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x00#8, 0xa5#8, 0x18#8, 0x12#8, 0x8c#8, 0xbc#8, 0x63#8, 0xe0#8, 0x38#8, 0x16#8, 0x4b#8, 0x14#8, 0x44#8, 0xfc#8, 0x00#8, 0xf0#8, 0x20#8, 0x30#8, 0xc1#8, 0xec#8, 0xf9#8, 0x8b#8, 0x52#8, 0x80#8, 0xe7#8, 0x4c#8, 0x17#8, 0x97#8, 0xe9#8, 0x0f#8, 0xdd#8, 0x8c#8, 0x0b#8, 0x32#8, 0x24#8, 0x00#8, 0x8a#8, 0x6f#8, 0x1c#8, 0x2e#8, 0x3b#8, 0x4d#8, 0x4e#8, 0x5f#8, 0x9a#8, 0x0b#8, 0x1c#8, 0x2d#8, 0x3e#8, 0x4f#8, 0x5a#8, 0x6b#8, 0x01#8, 0x00#8, 0x5d#8, 0x3e#8, 0x2f#8, 0x10#8, 0x7a#8, 0x8b#8, 0x4c#8, 0x9d#8, 0x8e#8, 0x0f#8, 0xa1#8, 0xb2#8, 0xc3#8, 0xd4#8, 0xe5#8, 0xf6#8, 0x01#8]))
            (.leaf ([0x85#8, 0xa2#8, 0xb6#8, 0x52#8, 0x2c#8, 0xfb#8, 0xc6#8, 0x7f#8, 0x94#8, 0x54#8, 0x76#8, 0x61#8, 0x13#8, 0xa6#8, 0xa0#8, 0x48#8, 0x88#8, 0x1c#8, 0x1c#8, 0x00#8, 0x78#8, 0xa0#8, 0xbd#8, 0x97#8, 0xd2#8, 0x8b#8, 0x3b#8, 0x8a#8, 0xf6#8, 0x34#8, 0x7a#8, 0x24#8, 0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x4d#8, 0x65#8, 0x73#8, 0x73#8, 0x61#8, 0x67#8, 0x65#8, 0x4b#8, 0x65#8, 0x79#8, 0x73#8, 0x02#8])))
          (.branch
            (.leaf ([0x33#8, 0x75#8, 0x6a#8, 0xd2#8, 0x27#8, 0xd5#8, 0x0d#8, 0x43#8, 0x9c#8, 0x05#8, 0xec#8, 0x5a#8, 0xa9#8, 0x8e#8, 0x25#8, 0x31#8, 0x72#8, 0x12#8, 0x11#8, 0x14#8, 0x3a#8, 0xf2#8, 0x46#8, 0xe8#8, 0xc7#8, 0x52#8, 0x66#8, 0x0b#8, 0x17#8, 0x9a#8, 0xdf#8, 0x65#8, 0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x4d#8, 0x65#8, 0x73#8, 0x73#8, 0x61#8, 0x67#8, 0x65#8, 0x4b#8, 0x65#8, 0x79#8, 0x73#8, 0x03#8]))
            (.leaf ([]))))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf ([0x20#8, 0x8f#8, 0x71#8, 0xe9#8, 0xf4#8, 0xa5#8, 0x64#8, 0x57#8, 0xe2#8, 0xad#8, 0x1b#8, 0x4f#8, 0x9d#8, 0xb8#8, 0xb0#8, 0x15#8, 0x96#8, 0xa7#8, 0xb0#8, 0x80#8, 0xa8#8, 0xaa#8, 0xaa#8, 0x42#8, 0x7f#8, 0xb0#8, 0x69#8, 0x9a#8, 0xbc#8, 0x11#8, 0x57#8, 0xee#8]))
            (.leaf ([0x05#8, 0x5a#8, 0xf7#8, 0x79#8, 0xb4#8, 0x98#8, 0xd5#8, 0x84#8, 0x31#8, 0x51#8, 0xf4#8, 0x39#8, 0xcb#8, 0x89#8, 0xef#8, 0xff#8, 0x3e#8, 0xbd#8, 0x63#8, 0xf3#8, 0x4c#8, 0xb8#8, 0xfd#8, 0x9e#8, 0xd7#8, 0x56#8, 0x69#8, 0x9f#8, 0x65#8, 0x2d#8, 0x43#8, 0x01#8, 0x3c#8, 0x05#8, 0xf7#8, 0x6d#8, 0x50#8, 0xf3#8, 0x76#8, 0x88#8, 0x2c#8, 0x6f#8, 0xfb#8, 0xad#8, 0xce#8, 0x58#8, 0x4c#8, 0x24#8, 0x28#8, 0xaa#8, 0x82#8, 0xe8#8, 0x85#8, 0xe5#8, 0x15#8, 0xb5#8, 0x32#8, 0xc0#8, 0xb0#8, 0x48#8, 0x03#8, 0xff#8, 0x8b#8, 0xac#8, 0x7f#8, 0x62#8, 0x44#8, 0x0a#8, 0x21#8, 0x05#8, 0x23#8, 0x59#8, 0x0e#8, 0xf1#8, 0x7c#8, 0x3f#8, 0xa9#8, 0x25#8, 0x06#8, 0x63#8, 0xa3#8, 0x3d#8, 0xb8#8, 0xc4#8, 0x6c#8, 0xb6#8, 0x4a#8, 0xed#8, 0xf2#8, 0xb7#8, 0x20#8, 0xae#8, 0x12#8, 0x8c#8, 0x15#8, 0x3b#8, 0x71#8, 0xbe#8, 0x7d#8, 0x96#8, 0x9d#8, 0x24#8, 0x10#8, 0x00#8, 0x18#8, 0x00#8, 0x22#8, 0x10#8, 0xc0#8, 0xd8#8, 0xc3#8, 0xaf#8, 0x71#8, 0x69#8, 0xe6#8, 0xa5#8, 0xe2#8, 0xe6#8, 0xaa#8, 0xd3#8, 0x9a#8, 0xbf#8, 0x4b#8, 0x5b#8, 0x2a#8, 0x25#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x00#8, 0x86#8, 0x58#8, 0x5a#8, 0x4c#8, 0x2f#8, 0x55#8, 0xa4#8, 0xa2#8, 0xd5#8, 0x8a#8, 0xee#8, 0x56#8, 0xab#8, 0x52#8, 0xdc#8, 0x37#8, 0x85#8, 0x62#8, 0x8f#8, 0xa4#8, 0x48#8, 0xe6#8, 0x34#8, 0xe4#8, 0x78#8, 0xc8#8, 0xdc#8, 0x86#8, 0x6a#8, 0xdf#8, 0x8c#8, 0x96#8, 0x32#8, 0x24#8, 0x00#8, 0x8a#8, 0x6f#8, 0x1c#8, 0x2e#8, 0x3b#8, 0x4d#8, 0x4e#8, 0x5f#8, 0x9a#8, 0x0b#8, 0x1c#8, 0x2d#8, 0x3e#8, 0x4f#8, 0x5a#8, 0x6b#8, 0x01#8, 0x00#8, 0x5d#8, 0x3e#8, 0x2f#8, 0x10#8, 0x7a#8, 0x8b#8, 0x4c#8, 0x9d#8, 0x8e#8, 0x0f#8, 0xa1#8, 0xb2#8, 0xc3#8, 0xd4#8, 0xe5#8, 0xf6#8, 0x01#8])))
          (.branch
            (.leaf ([0xd0#8, 0x61#8, 0xf8#8, 0xfd#8, 0x8f#8, 0xde#8, 0x2a#8, 0x35#8]))
            (.leaf ([0xd3#8, 0xbe#8, 0x5b#8, 0xa1#8, 0x0b#8, 0xcc#8, 0x24#8, 0x85#8, 0x9b#8, 0x22#8, 0x7c#8, 0x80#8, 0x9b#8, 0x0b#8, 0x96#8, 0x43#8, 0x69#8, 0xa5#8, 0x1c#8, 0xe1#8, 0x89#8, 0xc2#8, 0x80#8, 0x9d#8, 0x2b#8, 0x4c#8, 0xe7#8, 0x20#8, 0x24#8, 0xd9#8, 0x8f#8, 0xfd#8]))))
        (.branch
          (.branch
            (.leaf ([0x85#8, 0x99#8, 0x19#8, 0x49#8, 0xf7#8, 0xc2#8, 0x72#8, 0x50#8, 0x0f#8, 0xc9#8, 0x52#8, 0x23#8, 0xed#8, 0xc6#8, 0xf9#8, 0xc3#8, 0x19#8, 0x66#8, 0x24#8, 0xa6#8, 0xde#8, 0x4f#8, 0x5c#8, 0x06#8, 0xa2#8, 0x2b#8, 0x35#8, 0xd9#8, 0xd5#8, 0x72#8, 0x8d#8, 0xac#8]))
            (.leaf ([0x85#8, 0xa2#8, 0xb6#8, 0x52#8, 0x2c#8, 0xfb#8, 0xc6#8, 0x7f#8, 0x94#8, 0x54#8, 0x76#8, 0x61#8, 0x13#8, 0xa6#8, 0xa0#8, 0x48#8, 0x88#8, 0x1c#8, 0x1c#8, 0x00#8, 0x78#8, 0xa0#8, 0xbd#8, 0x97#8, 0xd2#8, 0x8b#8, 0x3b#8, 0x8a#8, 0xf6#8, 0x34#8, 0x7a#8, 0x24#8])))
          (.branch
            (.leaf ([0x33#8, 0x75#8, 0x6a#8, 0xd2#8, 0x27#8, 0xd5#8, 0x0d#8, 0x43#8, 0x9c#8, 0x05#8, 0xec#8, 0x5a#8, 0xa9#8, 0x8e#8, 0x25#8, 0x31#8, 0x72#8, 0x12#8, 0x11#8, 0x14#8, 0x3a#8, 0xf2#8, 0x46#8, 0xe8#8, 0xc7#8, 0x52#8, 0x66#8, 0x0b#8, 0x17#8, 0x9a#8, 0xdf#8, 0x65#8]))
            (.leaf ([0xfb#8, 0xd3#8, 0xbe#8, 0x1d#8, 0xee#8, 0x33#8, 0xd7#8, 0xe3#8])))))
      (.branch
        (.branch
          (.branch
            (.leaf ([0x63#8, 0xb4#8, 0xfa#8, 0xab#8, 0xe8#8, 0x1b#8, 0x65#8, 0x8b#8, 0xc1#8, 0x2e#8, 0xcb#8, 0x18#8, 0x83#8, 0x4b#8, 0x4b#8, 0x67#8, 0xcc#8, 0x76#8, 0x40#8, 0xa0#8, 0x0e#8, 0xb6#8, 0x0d#8, 0x16#8, 0x5d#8, 0x62#8, 0x3e#8, 0xee#8, 0x02#8, 0x59#8, 0xd3#8, 0x64#8]))
            (.leaf ([0x8e#8, 0x2c#8, 0xfc#8, 0x3a#8, 0x55#8, 0xa2#8, 0x71#8, 0xf6#8])))
          (.branch
            (.leaf ([0x2f#8, 0x48#8, 0xb4#8, 0x4d#8, 0xe5#8, 0x90#8, 0xce#8, 0x41#8, 0xaa#8, 0xb6#8, 0xb1#8, 0x84#8, 0x59#8, 0x92#8, 0x86#8, 0xbc#8, 0xdf#8, 0x53#8, 0x4c#8, 0xf7#8, 0x60#8, 0xb9#8, 0x82#8, 0x3f#8, 0x25#8, 0xfc#8, 0xe5#8, 0x9b#8, 0xfe#8, 0x1e#8, 0xdd#8, 0x43#8]))
            (.leaf ([0x05#8, 0x5a#8, 0xf7#8, 0x79#8, 0xb4#8, 0x98#8, 0xd5#8, 0x84#8, 0x31#8, 0x51#8, 0xf4#8, 0x39#8, 0xcb#8, 0x89#8, 0xef#8, 0xff#8, 0x3e#8, 0xbd#8, 0x63#8, 0xf3#8, 0x4c#8, 0xb8#8, 0xfd#8, 0x9e#8, 0xd7#8, 0x56#8, 0x69#8, 0x9f#8, 0x65#8, 0x2d#8, 0x43#8, 0x01#8, 0x3c#8, 0x05#8, 0xf7#8, 0x6d#8, 0x50#8, 0xf3#8, 0x76#8, 0x88#8, 0x2c#8, 0x6f#8, 0xfb#8, 0xad#8, 0xce#8, 0x58#8, 0x4c#8, 0x24#8, 0x28#8, 0xaa#8, 0x82#8, 0xe8#8, 0x85#8, 0xe5#8, 0x15#8, 0xb5#8, 0x32#8, 0xc0#8, 0xb0#8, 0x48#8, 0x03#8, 0xff#8, 0x8b#8, 0xac#8, 0x7f#8, 0x62#8, 0x44#8, 0x0a#8, 0x21#8, 0x05#8, 0x23#8, 0x59#8, 0x0e#8, 0xf1#8, 0x7c#8, 0x3f#8, 0xa9#8, 0x25#8, 0x06#8, 0x63#8, 0xa3#8, 0x3d#8, 0xb8#8, 0xc4#8, 0x6c#8, 0xb6#8, 0x4a#8, 0xed#8, 0xf2#8, 0xb7#8, 0x20#8, 0xae#8, 0x12#8, 0x8c#8, 0x15#8, 0x3b#8, 0x71#8, 0xbe#8, 0x7d#8, 0x96#8, 0x9d#8, 0x24#8, 0x10#8, 0x00#8, 0x18#8, 0x00#8, 0x22#8, 0x10#8, 0xc0#8, 0xd8#8, 0xc3#8, 0xaf#8, 0x71#8, 0x69#8, 0xe6#8, 0xa5#8, 0xe2#8, 0xe6#8, 0xaa#8, 0xd3#8, 0x9a#8, 0xbf#8, 0x4b#8, 0x5b#8, 0x2a#8, 0x25#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x00#8, 0x86#8, 0x58#8, 0x5a#8, 0x4c#8, 0x2f#8, 0x55#8, 0xa4#8, 0xa2#8, 0xd5#8, 0x8a#8, 0xee#8, 0x56#8, 0xab#8, 0x52#8, 0xdc#8, 0x37#8, 0x85#8, 0x62#8, 0x8f#8, 0xa4#8, 0x48#8, 0xe6#8, 0x34#8, 0xe4#8, 0x78#8, 0xc8#8, 0xdc#8, 0x86#8, 0x6a#8, 0xdf#8, 0x8c#8, 0x96#8, 0x32#8, 0x24#8, 0x00#8, 0x8a#8, 0x6f#8, 0x1c#8, 0x2e#8, 0x3b#8, 0x4d#8, 0x4e#8, 0x5f#8, 0x9a#8, 0x0b#8, 0x1c#8, 0x2d#8, 0x3e#8, 0x4f#8, 0x5a#8, 0x6b#8, 0x01#8, 0x00#8, 0x5d#8, 0x3e#8, 0x2f#8, 0x10#8, 0x7a#8, 0x8b#8, 0x4c#8, 0x9d#8, 0x8e#8, 0x0f#8, 0xa1#8, 0xb2#8, 0xc3#8, 0xd4#8, 0xe5#8, 0xf6#8, 0x01#8]))))
        (.branch
          (.branch
            (.leaf ([0x05#8, 0x5a#8, 0xf7#8, 0x79#8, 0xb4#8, 0x98#8, 0xd5#8, 0x84#8, 0x31#8, 0x51#8, 0xf4#8, 0x39#8, 0xcb#8, 0x89#8, 0xef#8, 0xff#8, 0x3e#8, 0xbd#8, 0x63#8, 0xf3#8, 0x4c#8, 0xb8#8, 0xfd#8, 0x9e#8, 0xd7#8, 0x56#8, 0x69#8, 0x9f#8, 0x65#8, 0x2d#8, 0x43#8, 0x01#8, 0x3c#8, 0x05#8, 0xf7#8, 0x6d#8, 0x50#8, 0xf3#8, 0x76#8, 0x88#8, 0x2c#8, 0x6f#8, 0xfb#8, 0xad#8, 0xce#8, 0x58#8, 0x4c#8, 0x24#8, 0x28#8, 0xaa#8, 0x82#8, 0xe8#8, 0x85#8, 0xe5#8, 0x15#8, 0xb5#8, 0x32#8, 0xc0#8, 0xb0#8, 0x48#8, 0x03#8, 0xff#8, 0x8b#8, 0xac#8, 0x7f#8, 0x62#8, 0x44#8, 0x0a#8, 0x21#8, 0x05#8, 0x5b#8, 0xfc#8, 0x85#8, 0xa3#8, 0xb0#8, 0x8f#8, 0x59#8, 0x13#8, 0x72#8, 0x40#8, 0xd4#8, 0x2f#8, 0xa1#8, 0x30#8, 0x80#8, 0x96#8, 0xa3#8, 0x73#8, 0x10#8, 0xc8#8, 0x6b#8, 0x3a#8, 0xe2#8, 0xbc#8, 0x82#8, 0x0d#8, 0x6f#8, 0x0a#8, 0x37#8, 0xbf#8, 0xd3#8, 0x3f#8, 0x10#8, 0x00#8, 0x18#8, 0x00#8, 0x22#8, 0x10#8, 0xfa#8, 0xac#8, 0x14#8, 0x17#8, 0x85#8, 0x07#8, 0xff#8, 0xe2#8, 0x71#8, 0xa3#8, 0x85#8, 0x9f#8, 0x04#8, 0xc6#8, 0xf0#8, 0x5d#8, 0x2a#8, 0x25#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x00#8, 0xa5#8, 0x18#8, 0x12#8, 0x8c#8, 0xbc#8, 0x63#8, 0xe0#8, 0x38#8, 0x16#8, 0x4b#8, 0x14#8, 0x44#8, 0xfc#8, 0x00#8, 0xf0#8, 0x20#8, 0x30#8, 0xc1#8, 0xec#8, 0xf9#8, 0x8b#8, 0x52#8, 0x80#8, 0xe7#8, 0x4c#8, 0x17#8, 0x97#8, 0xe9#8, 0x0f#8, 0xdd#8, 0x8c#8, 0x0b#8, 0x32#8, 0x24#8, 0x00#8, 0x8a#8, 0x6f#8, 0x1c#8, 0x2e#8, 0x3b#8, 0x4d#8, 0x4e#8, 0x5f#8, 0x9a#8, 0x0b#8, 0x1c#8, 0x2d#8, 0x3e#8, 0x4f#8, 0x5a#8, 0x6b#8, 0x01#8, 0x00#8, 0x5d#8, 0x3e#8, 0x2f#8, 0x10#8, 0x7a#8, 0x8b#8, 0x4c#8, 0x9d#8, 0x8e#8, 0x0f#8, 0xa1#8, 0xb2#8, 0xc3#8, 0xd4#8, 0xe5#8, 0xf6#8, 0x01#8]))
            (.leaf ([0x83#8, 0x54#8, 0x7d#8, 0x0e#8, 0x0b#8, 0x34#8, 0x5b#8, 0x26#8, 0x9a#8, 0x2f#8, 0xa1#8, 0x69#8, 0x19#8, 0xba#8, 0x48#8, 0x5a#8, 0x3f#8, 0xa6#8, 0x1d#8, 0x47#8, 0x06#8, 0xff#8, 0x18#8, 0xf6#8, 0x65#8, 0x8c#8, 0x33#8, 0xb4#8, 0x47#8, 0x4c#8, 0x12#8, 0xc1#8])))
          (.branch
            (.leaf ([0xba#8, 0xf3#8, 0x17#8, 0x40#8, 0x24#8, 0x9e#8, 0xab#8, 0x86#8, 0x62#8, 0x0e#8, 0x25#8, 0x13#8, 0xc8#8, 0xd2#8, 0x01#8, 0x1e#8, 0x14#8, 0x13#8, 0x06#8, 0x2a#8, 0x02#8, 0x72#8, 0x17#8, 0x06#8, 0x8b#8, 0xf5#8, 0x25#8, 0x7b#8, 0x6e#8, 0xb6#8, 0x9c#8, 0xa9#8]))
            (.leaf ([])))))))

def dagBytesReal (id : Nat) : HwBytes :=
  if id < 170 then dagBytes id else dagBytesTailTree.get (id - 170)

private theorem dag_real_nodes_ok_chunk0 :
    ((List.range' 0 50).all fun id => dagNodeRealFullOk dagOp dagBytesReal id) = true := by
  decide +kernel

private theorem dag_real_nodes_ok_chunk1 :
    ((List.range' 50 50).all fun id => dagNodeRealFullOk dagOp dagBytesReal id) = true := by
  decide +kernel

private theorem dag_real_nodes_ok_chunk2 :
    ((List.range' 100 50).all fun id => dagNodeRealFullOk dagOp dagBytesReal id) = true := by
  decide +kernel

private theorem dag_real_nodes_ok_chunk3 :
    ((List.range' 150 50).all fun id => dagNodeRealFullOk dagOp dagBytesReal id) = true := by
  decide +kernel

theorem dag_real_nodes_ok : ∀ id < dagSize, dagNodeRealFullOk dagOp dagBytesReal id = true := by
  intro id hid
  have hds : id < 200 := hid
  by_cases h50 : id < 50
  · exact List.all_eq_true.mp dag_real_nodes_ok_chunk0 id (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · by_cases h100 : id < 100
    · exact List.all_eq_true.mp dag_real_nodes_ok_chunk1 id (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · by_cases h150 : id < 150
      · exact List.all_eq_true.mp dag_real_nodes_ok_chunk2 id (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      · exact List.all_eq_true.mp dag_real_nodes_ok_chunk3 id (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private theorem dag_real_no_0100_all :
    ((List.range dagSize).all fun id => !(dagOp id).isAI || !endsWith0100 (dagBytesReal id)) = true := by
  decide +kernel

theorem dag_real_no_ai_0100 {id : Nat} (hid : id < dagSize) (hai : (dagOp id).isAI = true) :
    ¬ ([0x01#8, 0x00#8] <:+ dagBytesReal id) :=
  dag_no_ai_0100_of_all dag_real_no_0100_all hid hai

private def fastKey (bs : HwBytes) : Nat :=
  bs.length + 2048 * bytesToNat (bs.take 16)

private def dagRealBucketTree : BinTree (List (Nat × Bool × Nat)) :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.branch
              (.branch
                (.branch
                  (.leaf ([(0, false, 0), (1, false, 1), (7, false, 32), (22, true, 219349004002725827558945059677947725086752), (33, false, 355607467135054686927656690668504245862433), (34, false, 438734217543343340991257328503118322728994), (36, false, 113498391434394384999671696468094893948968), (42, false, 401482028371254001250639595933713857249313), (43, false, 335351007290974263734030744052336787718178), (45, false, 578948729182115600900809570295944244625446), (50, false, 666885033699823177100804886858581737472034), (52, false, 537850173737965028185074634660990080253990), (56, false, 8388673), (59, false, 9223384215151706182), (66, false, 257543979927005024580053730682866293014566)]))
                  (.leaf ([(23, true, 332572386579477835879352225787727514435616)])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([(163, true, 248531058867602894764017804034572577800208)]))))
              (.branch
                (.branch
                  (.leaf ([(171, true, 59046659246605778039069116978585887375392), (172, false, 59046659246605778039069116978585887375411)]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([(102, false, 219365196862240683783840746051405815676960), (154, true, 520915205395501007305048942484447842992160)]))
                  (.leaf ([])))))
            (.branch
              (.branch
                (.branch
                  (.leaf ([(24, true, 32832)]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([(125, true, 377566229992751676898411246627868966027296)]))
                  (.leaf ([(178, true, 188186820897979402083517882041916906700832), (179, true, 7846132004975885058056)]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([(121, true, 147634023984153020342296842068218815021088), (122, false, 147634023984153020342296842068218815021103)])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([]))))))
          (.branch
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([(89, true, 648554001248550591318128339232388311826464), (90, false, 648554001248550591318128339232388311826511)]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([(32, false, 504996679728707551318087350091278783956512)])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([(139, true, 335926949320764805418809239597496322703392)])))))
            (.branch
              (.branch
                (.branch
                  (.leaf ([(21, true, 17722645280701353617053140104648718860320), (100, true, 660492980456313797251814021873529264324640)]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([(25, true, 489351253851603188616288727224749453918240), (149, true, 61499309873166649207768924615683236610080)]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))))))
        (.branch
          (.branch
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([(160, true, 106589034346905850272758364667223601848352), (161, false, 106589034346905850272758364667223601848371)])))
                (.branch
                  (.leaf ([(111, false, 130203217608937631658265359248328452350087), (116, false, 130203217608937631658265359248328452350095), (164, false, 167795221660459694883430282319133448216711), (169, false, 167795221660459694883430282319133448216719)]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([(86, true, 411382142580249167958006861710842033020960)]))
                  (.leaf ([(75, true, 243793458583014229827321977406974801159712), (76, true, 169654479272956249173285490293201244200992), (140, true, 281625859484656706122699298777132045901856), (141, false, 281625859484656706122699298777132045901903)])))))
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([]))))))
          (.branch
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([(123, true, 120536109231576538044966952039639410827296)])))
                (.branch
                  (.leaf ([(129, true, 548249613919802822746877648210515749135904)]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))))
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([(104, true, 167389434616488847687757848990965787713568)]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([(190, true, 155620025550823945837736844123182629642272)]))))))))
      (.branch
        (.branch
          (.branch
            (.branch
              (.branch
                (.branch
                  (.leaf ([(3, false, 4097), (153, true, 354108298891011206940843304009671253168160)]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([(180, true, 204385980270852844336837393648895261544480)]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([(87, true, 605001176065621159408121348931423276175392), (88, false, 605001176065621159408121348931423276175439)])))
                (.branch
                  (.leaf ([(12, false, 13211734019), (44, false, 582102671706646780807609118447701564526629), (51, false, 138213924009539311276697790764351777083429), (58, false, 36028844590436421), (65, false, 575402666534133989703442172230304687394853)]))
                  (.leaf ([])))))
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([(127, true, 675231201918177371875025339163912650395680)])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([(124, true, 495113696610149359780664346177766446436384)])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([(133, true, 18976930722865281267900393015543006728224), (134, false, 18976930722865281267900393015543006728256)]))))))
          (.branch
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([(72, true, 88298589258422914207434366642810583666720)]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([(118, true, 5388564533667097283037833019032358440992)]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([(114, true, 81784785347122610386332257672055382298656), (115, true, 12125944237105535995912)]))
                  (.leaf ([])))))
            (.branch
              (.branch
                (.branch
                  (.leaf ([(29, true, 470176999032118416706346168594295277801504)]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([(26, true, 171501629134111174429458990375996587954208)]))
                  (.leaf ([(170, true, 385641155729847268548478884781092218261536)]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([(185, true, 81687157407703642298258003191265065029664)])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([(110, true, 255730424089455377286924017630561857687568)])))))))
        (.branch
          (.branch
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([(96, true, 79384899939255581213896398160694203527200)]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([(119, true, 56185480687547097125887576215624923951136)]))
                  (.leaf ([])))))
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([(28, true, 440113681026065260912228997038824116039712)])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([]))))))
          (.branch
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([(188, true, 649301301330751923576465357391681974202400), (189, true, 36368697943335119384584)])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))))
            (.branch
              (.branch
                (.branch
                  (.leaf ([(93, true, 297950468193576705175447983080423085371424), (158, true, 315397693085781456164995966093772480639008), (159, false, 315397693085781456164995966093772480639027)]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))))))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.branch
              (.branch
                (.branch
                  (.leaf ([(2, false, 2049), (37, false, 482758421587601659823315259001579671390249), (38, false, 235159047053515663149264608818146295941162), (39, false, 267463324648960073334496999702980213606443), (40, false, 174578939633745402678094713977327571175468), (41, false, 90718149177576802520810232899135208949805), (46, false, 468437730356215517933116439466331646986279), (47, false, 53553529089073205123322787895958533834792), (48, false, 468635985175183021283800976980420017522729), (49, false, 116939894948325258009243887186365453961249), (53, false, 400681848464898500299840857221985023821863), (54, false, 130504951263966020329553633849755430291496), (55, false, 655048013233448465235144052585109192706089), (57, false, 2147485762), (60, false, 2361186359078836766791), (61, false, 604463707924182212282440), (62, false, 154742709228590646344288329), (63, false, 529127531729743087804490081909088028985377), (64, false, 258380356722327682389168940795843790243874), (67, false, 422819840629580814232582628909209087903783), (68, false, 222644645789982601727517617617025458767912), (69, false, 548268038454906215232223232317352382564393), (103, false, 55243638577811511112987089950989032622117), (126, true, 647849347454497564254658138972276861175840), (156, false, 649373968388821427702827949221278432888869)]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([(11, false, 891821159024645), (35, false, 242724398339248789052327688055747462236199), (131, true, 33587319154970657965921700321417592244256), (136, false, 33587319154970657965921700321417592244352)]))
                  (.leaf ([])))))
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([(101, true, 644987045365222305021996176090947213101088)])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([(167, true, 337589202961320207961024282615503267399712), (168, true, 22133413610351130675208)])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([]))))))
          (.branch
            (.branch
              (.branch
                (.branch
                  (.leaf ([(109, true, 477043817044987075638388664113467307345952)]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([(70, true, 417015823656610828586178562586978563016736)]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))))
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))))))
        (.branch
          (.branch
            (.branch
              (.branch
                (.branch
                  (.leaf ([(5, false, 10241), (30, false, 696723236179378317216047382998926098442273), (31, false, 109276346403791485025829809133914110306337), (71, true, 508941358053030810426963468879269863106592), (112, false, 109276346403791485025829809133914110306472), (113, false, 696723236179378317216047382998926098442441), (165, false, 109276346403791485025829809133914110306472), (166, false, 696723236179378317216047382998926098442441), (176, false, 109276346403791485025829809133914110306472), (177, false, 696723236179378317216047382998926098442441), (186, false, 109276346403791485025829809133914110306472), (187, false, 696723236179378317216047382998926098442441), (196, false, 109276346403791485025829809133914110306472), (197, false, 696723236179378317216047382998926098442441)]))
                  (.leaf ([(175, true, 533496577640328935313930294284404126394400), (191, true, 197710953695993667246995009122364686608416), (192, false, 197710953695993667246995009122364686608435)])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))))
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([(105, true, 348434074416872008317811517631119093835808), (106, false, 348434074416872008317811517631119093835827)]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([(151, true, 638118387221696327315933193197182684080160), (152, true, 638118387221696327315933193197182684080192), (162, true, 127915858154825836994334645260514683889696)]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([(142, true, 45890995573753483246685910929697740138528), (143, false, 45890995573753483246685910929697740138575)]))
                  (.leaf ([]))))))
          (.branch
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([(157, true, 345090055137371466921083692966092621506592)])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))))
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([]))))))))
      (.branch
        (.branch
          (.branch
            (.branch
              (.branch
                (.branch
                  (.leaf ([(4, false, 6145)]))
                  (.leaf ([(193, true, 245776669769805959374623651726362264475680), (194, false, 245776669769805959374623651726362264475699)])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([(80, true, 387272196568666059924379261693176111306784), (81, false, 387272196568666059924379261693176111306816)]))))
              (.branch
                (.branch
                  (.leaf ([(98, true, 235477176356622170887940527751521213421600), (99, true, 235477176356622170887940527751521213421632), (128, true, 496607750641493558763091275343994469029920), (150, false, 496607750641493558763091275343994469029952)]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([(107, true, 661786060453428847875594261808120783902752), (108, false, 661786060453428847875594261808120783902771), (173, true, 281193343790119491996385833089445459597344), (174, false, 281193343790119491996385833089445459597363)]))
                  (.leaf ([(79, true, 4050215959657260397958425758107842320416), (82, false, 4050215959657260397958425758107842320480)])))))
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([(195, true, 183986904418313357304311372126465446811680)]))))
              (.branch
                (.branch
                  (.leaf ([(94, true, 505808097357406765690112110899987159291936), (95, false, 505808097357406765690112110899987159291951), (183, true, 133790065248437931446521403384124140001312), (184, false, 133790065248437931446521403384124140001331)]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([(78, true, 570296174105193292800815773741181494597664), (83, false, 570296174105193292800815773741181494597760)]))))))
          (.branch
            (.branch
              (.branch
                (.branch
                  (.leaf ([(130, true, 612581527338685571882175442857762597394464)]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([(145, true, 589285839730777068894975602432580416067616)]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([(73, true, 440166688521061545764705719487238596548640)])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))))
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([(74, true, 409701989768862455848757690008745848002592), (97, false, 409701989768862455848757690008745848002624)]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([(77, true, 345447097943078737218401669222778311137312), (84, false, 345447097943078737218401669222778311137440), (137, false, 345447097943078737218401669222778311137440), (146, true, 33420283982034512441751679695927732459552)]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([(198, true, 312020705661189434340270535364530682189856), (199, true, 33623343235884463937544)])))))))
        (.branch
          (.branch
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([(155, false, 646059830231079592258989262788322082437152)])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([(117, true, 196186426119812341802070122640725398075424)]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))))
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([(8, false, 144845407502752257737285648363780757960750), (9, false, 4834905835748970119415163975136098318), (10, false, 275749901419923333910809315364013749745682), (13, false, 144845407502752257737285648363780757960751), (14, false, 144845407502752257737285648363780757960751), (15, false, 144845407502752257737285648363780757960751), (16, false, 15468729802028297102645620457378854927), (17, false, 26102553768307624085876076939621611535), (18, false, 275749901419923333910809315364013749745683), (19, false, 275749901419923333910809315364013749745683), (20, false, 275749901419923333910809315364013749745683)]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([(27, true, 463210879740616120798571613799134119573536), (147, true, 138297413574995767275619031046009345521696), (148, false, 138297413574995767275619031046009345521711)]))))))
          (.branch
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([(120, true, 687519966815699982502981556426402163685408), (181, true, 513215691388484222360421081044499770210336), (182, false, 513215691388484222360421081044499770210355)]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([(91, true, 113474618257700345849677683446753909504032)])))))
            (.branch
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([]))))
              (.branch
                (.branch
                  (.leaf ([]))
                  (.leaf ([(92, true, 573353014851154043664337168664059292547104), (132, true, 150149974791174512787096048151640327714848), (135, false, 150149974791174512787096048151640327714912), (144, true, 163828388594939646976275674660806226475040)])))
                (.branch
                  (.leaf ([]))
                  (.leaf ([(6, false, 696898287454081973172991196020261297059872), (85, false, 696898287454081973172991196020261297060032), (138, false, 696898287454081973172991196020261297060032)]))))))))))

private def dagRealBucket (b : Nat) : List (Nat × Bool × Nat) := dagRealBucketTree.get b

private theorem dag_real_buckets_ok :
    ((List.range 256).all fun b => bucketNoCollision (dagRealBucket b)) = true := by
  decide +kernel

private theorem dag_real_in_bucket_all :
    ((List.range dagSize).all fun id =>
      decide ((id, (dagOp id).isAI, fastKey (dagBytesReal id)) ∈
        dagRealBucket (bytesBucketIdx (dagBytesReal id)))) = true := by
  decide +kernel

private theorem bytesBucketIdx_lt (bs : HwBytes) : bytesBucketIdx bs < 256 := by
  cases bs with
  | nil => decide
  | cons b _ => exact b.isLt

theorem dag_real_no_collision (id₁ : Nat) (hid₁ : id₁ < dagSize) (id₂ : Nat) (hid₂ : id₂ < dagSize)
    (hai : (dagOp id₁).isAI = true ∨ (dagOp id₂).isAI = true)
    (hbytes : dagBytesReal id₁ = dagBytesReal id₂) : id₁ = id₂ := by
  have h₁ : (id₁, (dagOp id₁).isAI, fastKey (dagBytesReal id₁)) ∈
      dagRealBucket (bytesBucketIdx (dagBytesReal id₁)) :=
    of_decide_eq_true (List.all_eq_true.mp dag_real_in_bucket_all id₁ (List.mem_range.mpr hid₁))
  have h₂ : (id₂, (dagOp id₂).isAI, fastKey (dagBytesReal id₂)) ∈
      dagRealBucket (bytesBucketIdx (dagBytesReal id₂)) :=
    of_decide_eq_true (List.all_eq_true.mp dag_real_in_bucket_all id₂ (List.mem_range.mpr hid₂))
  have hk : fastKey (dagBytesReal id₂) = fastKey (dagBytesReal id₁) := congrArg fastKey hbytes.symm
  have hb : bytesBucketIdx (dagBytesReal id₂) = bytesBucketIdx (dagBytesReal id₁) :=
    congrArg bytesBucketIdx hbytes.symm
  rw [hk, hb] at h₂
  have hbok : bucketNoCollision (dagRealBucket (bytesBucketIdx (dagBytesReal id₁))) = true :=
    List.all_eq_true.mp dag_real_buckets_ok _ (List.mem_range.mpr (bytesBucketIdx_lt _))
  exact bucketNoCollision_sound hbok h₁ h₂ hai

end Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision.DagDataReal
