import ThirdSound
import AuditTasks
import DblAudit0000
import DblAudit0001
import DblAudit0002
import DblAudit0003
import DblAudit0004
import DblAudit0005
import DblAudit0006
import DblAudit0007
import DblAudit0008
import DblAudit0009
import DblAudit0010
import DblAudit0011
import DblAudit0012
import DblAudit0013
import DblAudit0014
import DblAudit0015
import DblAudit0016
import DblAudit0017
import DblAudit0018
import DblAudit0019
import DblAudit0020
import DblAudit0021
import DblAudit0022
import DblAudit0023
import DblAudit0024
import DblAudit0025
import DblAudit0026
import DblAudit0027
import DblAudit0028
import DblAudit0029
import TrpAudit0000
import TrpAudit0064
import TrpAudit0128
import TrpAudit0192
import TrpAudit0256
import TrpAudit0320
import TrpAudit0384
import TrpAudit0448
import TrpAudit0512
import TrpAudit0576
import TrpAudit0640
import TrpAudit0704
import TrpAudit0768
import TrpAudit0832
import TrpAudit0896
import TrpAudit0960
import TrpAudit1024
import TrpAudit1088
import TrpAudit1152
import TrpAudit1216
import TrpAudit1280
import TrpAudit1344
import TrpAudit1408
import TrpAudit1472
import TrpAudit1536
import TrpAudit1600
import TrpAudit1664
import TrpAudit1728
import EndAudit0000
import EndAudit0001
import EndAudit0002
import EndAudit0003
import EndAudit0004
import EndAudit0005
import EndAudit0006
import EndAudit0007
import EndAudit0008
import EndAudit0009
import EndAudit0010
import EndAudit0011
import EndAudit0012
import EndAudit0013
import EndAudit0014
import EndAudit0015
import EndAudit0016
import EndAudit0017
import EndAudit0018
import EndAudit0019
import EndAudit0020
import EndAudit0021
import EndAudit0022

namespace Covering
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem assembledDbl : (List.range 30).all checkRootIndex = true := by
  have eq : List.range 30 = List.range' 0 1 ++ List.range' 1 1 ++ List.range' 2 1 ++ List.range' 3 1 ++ List.range' 4 1 ++ List.range' 5 1 ++ List.range' 6 1 ++ List.range' 7 1 ++ List.range' 8 1 ++ List.range' 9 1 ++ List.range' 10 1 ++ List.range' 11 1 ++ List.range' 12 1 ++ List.range' 13 1 ++ List.range' 14 1 ++ List.range' 15 1 ++ List.range' 16 1 ++ List.range' 17 1 ++ List.range' 18 1 ++ List.range' 19 1 ++ List.range' 20 1 ++ List.range' 21 1 ++ List.range' 22 1 ++ List.range' 23 1 ++ List.range' 24 1 ++ List.range' 25 1 ++ List.range' 26 1 ++ List.range' 27 1 ++ List.range' 28 1 ++ List.range' 29 1 := by native_decide
  rw [eq]
  simp only [List.all_append, DblAudit0000_ok, DblAudit0001_ok, DblAudit0002_ok, DblAudit0003_ok, DblAudit0004_ok, DblAudit0005_ok, DblAudit0006_ok, DblAudit0007_ok, DblAudit0008_ok, DblAudit0009_ok, DblAudit0010_ok, DblAudit0011_ok, DblAudit0012_ok, DblAudit0013_ok, DblAudit0014_ok, DblAudit0015_ok, DblAudit0016_ok, DblAudit0017_ok, DblAudit0018_ok, DblAudit0019_ok, DblAudit0020_ok, DblAudit0021_ok, DblAudit0022_ok, DblAudit0023_ok, DblAudit0024_ok, DblAudit0025_ok, DblAudit0026_ok, DblAudit0027_ok, DblAudit0028_ok, DblAudit0029_ok, Bool.and_true]
theorem assembledTrp : (List.range 1784).all checkThirdIndex = true := by
  have eq : List.range 1784 = List.range' 0 64 ++ List.range' 64 64 ++ List.range' 128 64 ++ List.range' 192 64 ++ List.range' 256 64 ++ List.range' 320 64 ++ List.range' 384 64 ++ List.range' 448 64 ++ List.range' 512 64 ++ List.range' 576 64 ++ List.range' 640 64 ++ List.range' 704 64 ++ List.range' 768 64 ++ List.range' 832 64 ++ List.range' 896 64 ++ List.range' 960 64 ++ List.range' 1024 64 ++ List.range' 1088 64 ++ List.range' 1152 64 ++ List.range' 1216 64 ++ List.range' 1280 64 ++ List.range' 1344 64 ++ List.range' 1408 64 ++ List.range' 1472 64 ++ List.range' 1536 64 ++ List.range' 1600 64 ++ List.range' 1664 64 ++ List.range' 1728 56 := by native_decide
  rw [eq]
  simp only [List.all_append, TrpAudit0000_ok, TrpAudit0064_ok, TrpAudit0128_ok, TrpAudit0192_ok, TrpAudit0256_ok, TrpAudit0320_ok, TrpAudit0384_ok, TrpAudit0448_ok, TrpAudit0512_ok, TrpAudit0576_ok, TrpAudit0640_ok, TrpAudit0704_ok, TrpAudit0768_ok, TrpAudit0832_ok, TrpAudit0896_ok, TrpAudit0960_ok, TrpAudit1024_ok, TrpAudit1088_ok, TrpAudit1152_ok, TrpAudit1216_ok, TrpAudit1280_ok, TrpAudit1344_ok, TrpAudit1408_ok, TrpAudit1472_ok, TrpAudit1536_ok, TrpAudit1600_ok, TrpAudit1664_ok, TrpAudit1728_ok, Bool.and_true]
theorem assembledEnd : (List.range 23).all checkTerminalsChunkIndex = true := by
  have eq : List.range 23 = List.range' 0 1 ++ List.range' 1 1 ++ List.range' 2 1 ++ List.range' 3 1 ++ List.range' 4 1 ++ List.range' 5 1 ++ List.range' 6 1 ++ List.range' 7 1 ++ List.range' 8 1 ++ List.range' 9 1 ++ List.range' 10 1 ++ List.range' 11 1 ++ List.range' 12 1 ++ List.range' 13 1 ++ List.range' 14 1 ++ List.range' 15 1 ++ List.range' 16 1 ++ List.range' 17 1 ++ List.range' 18 1 ++ List.range' 19 1 ++ List.range' 20 1 ++ List.range' 21 1 ++ List.range' 22 1 := by native_decide
  rw [eq]
  simp only [List.all_append, EndAudit0000_ok, EndAudit0001_ok, EndAudit0002_ok, EndAudit0003_ok, EndAudit0004_ok, EndAudit0005_ok, EndAudit0006_ok, EndAudit0007_ok, EndAudit0008_ok, EndAudit0009_ok, EndAudit0010_ok, EndAudit0011_ok, EndAudit0012_ok, EndAudit0013_ok, EndAudit0014_ok, EndAudit0015_ok, EndAudit0016_ok, EndAudit0017_ok, EndAudit0018_ok, EndAudit0019_ok, EndAudit0020_ok, EndAudit0021_ok, EndAudit0022_ok, Bool.and_true]

end Covering
