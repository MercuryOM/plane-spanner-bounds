import RData
namespace R42.L
set_option maxHeartbeats 80000000
theorem size_ok : sizes X Y W = true := by decide +kernel
theorem gen_ok : generic X Y = true := by decide +kernel
theorem price_ok : prices = true := by decide +kernel
end R42.L
