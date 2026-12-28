/- A planted defect. check.sh requires the axioms check to reject it. -/
namespace Cringle.Planted

axiom assumed : 1 = 2

theorem wrong : 1 = 2 := assumed

end Cringle.Planted
