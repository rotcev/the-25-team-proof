import AuditTasks
namespace Covering
set_option maxHeartbeats 0
set_option maxRecDepth 4000
theorem TrpAudit1728_ok : ((List.range' 1728 56).all checkThirdIndex) = true := by native_decide
#print axioms TrpAudit1728_ok
end Covering
