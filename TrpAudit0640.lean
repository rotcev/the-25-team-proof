import AuditTasks
namespace Covering
set_option maxHeartbeats 0
set_option maxRecDepth 4000
theorem TrpAudit0640_ok : ((List.range' 640 64).all checkThirdIndex) = true := by native_decide
#print axioms TrpAudit0640_ok
end Covering
