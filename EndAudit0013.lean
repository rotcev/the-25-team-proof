import AuditTasks
namespace Covering
set_option maxHeartbeats 0
set_option maxRecDepth 4000
theorem EndAudit0013_ok : ((List.range' 13 1).all checkTerminalsChunkIndex) = true := by native_decide
#print axioms EndAudit0013_ok
end Covering
