import AuditTasks
namespace Covering
set_option maxHeartbeats 0
set_option maxRecDepth 4000
theorem TrpAudit1664_ok : ((List.range' 1664 64).all checkThirdIndex) = true := by native_decide
#print axioms TrpAudit1664_ok
end Covering
