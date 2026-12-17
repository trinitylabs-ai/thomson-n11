import EarlyJetNative
import EarlyJetKroInt

namespace Thomson.EarlyJet.Kro

def source (i j : Packet.S) : Atom :=
  ⟨Packet.dd i j,Packet.cc i j,Packet.zz i j,Packet.k1 i j,Packet.k2 i j,Packet.k3 i j⟩

end Thomson.EarlyJet.Kro
