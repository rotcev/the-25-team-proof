import AuditTasks
namespace Covering
set_option maxHeartbeats 0
set_option maxRecDepth 4000
theorem TrpAudit0576_ok : ((List.range' 576 64).all checkThirdIndex) = true := by native_decide
#print axioms TrpAudit0576_ok
end Covering
