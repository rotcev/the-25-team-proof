import AuditTasks
namespace Covering
set_option maxHeartbeats 0
set_option maxRecDepth 4000
theorem EndAudit0004_ok : ((List.range' 4 1).all checkTerminalsChunkIndex) = true := by native_decide
#print axioms EndAudit0004_ok
end Covering
