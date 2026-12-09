import MuCharProof1055
import MuAPBridge1055

namespace MuAPDirect1055

theorem main : TwoPlan.MuAP :=
  fun hm hs => MuAPBridge1055.ap_of_char (MuCharProof1055.main hm hs)

end MuAPDirect1055
