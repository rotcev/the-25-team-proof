import AuditTasks
namespace Covering
set_option maxHeartbeats 0
set_option maxRecDepth 4000
theorem DblAudit0021_ok : ((List.range' 21 1).all checkRootIndex) = true := by native_decide
#print axioms DblAudit0021_ok
end Covering
