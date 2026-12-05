import AuditTasks
namespace Covering
set_option maxHeartbeats 0
set_option maxRecDepth 4000
theorem TrpAudit0768_ok : ((List.range' 768 64).all checkThirdIndex) = true := by native_decide
#print axioms TrpAudit0768_ok
end Covering
