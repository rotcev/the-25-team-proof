import Links
namespace Covering
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def linkData0 : List (List Nat) := [

]
theorem linkData0_checked : linkCheck 0 linkData0 = true := by native_decide
#print axioms linkData0_checked
end Covering
