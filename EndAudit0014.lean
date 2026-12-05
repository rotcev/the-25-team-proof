import AuditTasks
namespace Covering
set_option maxHeartbeats 0
set_option maxRecDepth 4000
theorem EndAudit0014_ok : ((List.range' 14 1).all checkTerminalsChunkIndex) = true := by native_decide
#print axioms EndAudit0014_ok
end Covering
