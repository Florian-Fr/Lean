import HananiTutteGenusThree.GridRemoved

namespace HananiTutteGenusThree.Grid
set_option maxHeartbeats 300000

theorem card_removed : Fintype.card {p : HAll // Removed p}=16 :=
  (Fintype.card_congr removedEquiv).trans (by simp only [Fintype.card_prod,Fintype.card_fin])

end HananiTutteGenusThree.Grid
