import GraphStarFront
import GraphStarTrial
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
open Envelope725 PhysicalAngle725 Span725 CorridorQ Route725 Concrete725
open CorridorQ.Input725
namespace CorridorQ.Physical725.Reprice.Ledger
open Thomson.Price725 Thomson.Price725.Scalar
open Thomson.Radix Thomson.Radix.Collection
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9800000
set_option Elab.async false


open Thomson.Label725 G725Local
namespace Direct
def insertion (v : Word) := List.insertionSort (fun a b : Digit => a ≤ b) v
theorem insertionE : insertion = canon := by
  funext v
  exact (List.mergeSort_eq_insertionSort (fun a b : Digit => a ≤ b) v).symm

def unpack : ℕ → ℕ → List Factor
  | 0,_ => []
  | _+1,0 => []
  | d+1,i+1 => letter ⟨i%1024,Nat.mod_lt _ (by decide)⟩ :: unpack d (i/1024)
theorem unpackE (n k : ℕ) (h : k ≤ n) : unpack n k = decode k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    rw [this, unpack, decode]
  | succ n ih =>
    cases k with
    | zero => rw [unpack,decode]
    | succ i => rw [unpack,decode,ih (i/1024) (by omega)]
def unroll (n : ℕ) := unpack n n
theorem unrollE : unroll = decode := funext fun k => unpackE k k le_rfl
def compress (v : Word) := if v.isEmpty then 0 else 2048 + encode (insertion v) + 1
theorem compressE : compress = key := by unfold compress key; rw [insertionE]
def termsFast (v : Poly) : Vec := v.map fun t => (compress t.1,t.2)
theorem termsFastE : termsFast = post := by
  funext v
  induction v with
  | nil => rfl
  | cons t v hv =>
    obtain ⟨w,c⟩ := t
    rw [post,←hv,termsFast,termsFast,List.map_cons,compressE]
def fastRoute (s : Scale) : Scale :=
  { s with
    coord := fun i => if i < 2048 then s.coord i else .bounded (unroll (i-2048))
    magnitude := fun i => if i < 2048 then s.magnitude i else s.width }
theorem fastRouteE : fastRoute = routed := by unfold fastRoute routed; rw [unrollE]

def fastUnivar (i j : Vertex) (k : ℕ) : ℕ := compress (List.replicate k (pairCode i j))
theorem fastUnivarE : @fastUnivar = @univar := by
  unfold fastUnivar univar; rw [compressE]
def fastConvertV (i j : Vertex) (a b c d : ℤ) : Vec :=
  [(0,-16*(a+b+c+d)),
   (pairSlot i j 3,8*(a+2*b+3*c+4*d)),(pairSlot i j 5,-4*(b+3*c+6*d)),
   (pairSlot i j 7,2*(c+4*d)),(pairSlot i j 9,-d),
   (fastUnivar i j 1,16*a),(fastUnivar i j 2,16*b),(fastUnivar i j 3,16*c),(fastUnivar i j 4,16*d)]
theorem fastConvertVE : @fastConvertV = @convertV := by
  unfold fastConvertV convertV; rw [fastUnivarE]
def fastArm (u : Conversion) : Arm := (u.den,fastConvertV u.i u.j u.a u.b u.c u.d)
theorem fastArmE : @fastArm = @Conversion.arm := by
  unfold fastArm Conversion.arm; rw [fastConvertVE]
def fastFaceV (d : Packet) (f k i j : ℕ) :=
  termsFast (pref (faceBasis f k i ++ faceBasis f k j) 1 (boxB d f k))
theorem fastFaceVE : @fastFaceV = @faceV := by
  unfold fastFaceV faceV; rw [termsFastE]
def fastPoleV (a : ℕ) : ℕ → ℕ → ℕ → Vec
  | 0,i,j => [(compress (basis0 a i ++ basis0 a j),1)]
  | 1,i,j => termsFast (pole1 a i j)
  | _+2,i,j => termsFast (pole2 a i j)
theorem fastPoleVE : @fastPoleV = @poleV := by
  funext a k i j; rcases k with _|(_|k) <;> simp only [fastPoleV,poleV,compressE, termsFastE]
def fastJointV (l i j : ℕ) := termsFast (leg (jointW (pin i) (pin j)) l)
theorem fastJointVE : @fastJointV = @jointV := by
  unfold fastJointV jointV; rw [termsFastE]
def fastLocalTerm (d : Packet) (r : Array725.Line) (b : PanelGrid) (num : ℕ) : Atom → Arm
  | .loc i j inv tight => locTerm d (localSlot d.domain r.ps (9*(11*i+j))) b num inv tight
  | .hankel i j inv => contract b (vectorH (ix i) (ix j) inv) num blockUnit
  | .face f k => contract b (fastFaceV d f k) num (blockUnit*scaleN.toNat^2)
  | .star a k => contract b (fastPoleV a k) num (blockUnit * (if k = 2 then 2 else 1))
  | .harmonic l => contract b (fastJointV l) num (blockUnit*8)
theorem fastLocalTermE : @fastLocalTerm = @localTerm := by
  funext d r b m a; cases a <;> simp only [fastLocalTerm,localTerm,fastFaceVE, fastPoleVE, fastJointVE]
def fastLocalList (d : Packet) (r : Array725.Line) (e : Entry) : List Arm :=
  let tape := PriceCodec725.tape e.idx
  (List.finRange e.codes.length).map fun j =>
    fastLocalTerm d r (readLocal e.fmt e.codes[j]) (Capsule725.get tape j.val) (atomAt e j.val)
theorem fastLocalListE : @fastLocalList = @localList := by
  unfold fastLocalList localList; rw [fastLocalTermE]
def fastChargeOf (d : Packet) (D : ℕ) (v : ℕ) : PhysicalCharge → Arm
| .pair i j s => (D*scaleN.toNat^2,termsFast (multiples (v:ℤ) (pairWord d i j s)))
| .face k c a s => (D*(2^72*scaleN.toNat^2),termsFast (multiples (v:ℤ) (detPoly d k c a s)))
| .cap => (D*1000000000000,(0,(v:ℤ)*40596450508191) :: inverseVec (-(v:ℤ)*1000000000000))
theorem fastChargeOfE : @fastChargeOf = @chargeOf := by
  funext d m v a; cases a <;> simp only [fastChargeOf,chargeOf,termsFastE]
def fastCharges (d : Packet) (D : ℕ) (ts : List (ℕ × PhysicalCharge)) :=
  ts.map fun u => fastChargeOf d D u.1 u.2
theorem fastChargesE : @fastCharges = @charges := by
  unfold fastCharges charges; rw [fastChargeOfE]
def fastPayPlan (i : ℕ) (d : Packet) (s : Scale) (D : ℕ)
    (xs : List Conversion) (others : List Arm) : Plan :=
  ⟨s,D, angularNums (Capsule725.page i), xs,
    fastCharges d unit725 (getCharges (Capsule725.page i)) ++ others⟩
theorem fastPayPlanE : @fastPayPlan = @payPlan := by
  unfold fastPayPlan payPlan; rw [fastChargesE]
def fastPrefixPlan {i : ℕ} (t : Tables i) (r : Array725.Line) (D : ℕ)
    (changes : List Conversion) (extra : List Arm) : Plan :=
  let d := source r.k
  fastPayPlan i d (localScale d r) D changes (fastLocalList d r t.e ++ extra)
theorem fastPrefixPlanE : @fastPrefixPlan = @prefixPlan := by
  funext i; unfold fastPrefixPlan prefixPlan; rw [fastLocalListE, fastPayPlanE]
def fastPolyArm (d : ℕ) (w : ℤ) (cs : Poly) : Arm :=
  (d*faceD,termsFast (multiples w cs))
theorem fastPolyArmE : @fastPolyArm = @polyArm := by
  unfold fastPolyArm polyArm; rw [termsFastE]
def fastAngleV (a : AngleNumerators) (d : Route725.Chart) (i : Site) : List Arm :=
  let faces := mesh725.filter fun f => hasVertex f i
  [fastPolyArm a.den (a.lower i) (panel i d.h faces),
   fastPolyArm a.den (-(a.upper i:ℤ)) (panel i d.l faces),
   piArm a.den (2*((a.upper i:ℤ) - (a.lower i:ℤ)))]
theorem fastAngleVE : @fastAngleV = @angleV := by
  unfold fastAngleV angleV; rw [fastPolyArmE]
def fastAngleE (a : AngleNumerators) (d : Route725.Chart) (r : Angular.Row) : List Arm :=
  [fastPolyArm a.den (-(a.edge r:ℤ)) (orient (d.c r) r.c r.a r.b ++ orient (d.d r) r.d r.a r.b),
   piArm a.den (a.edge r)]
theorem fastAngleEE : @fastAngleE = @angleE := by
  unfold fastAngleE angleE; rw [fastPolyArmE]
def fastChargeAngles (a : AngleNumerators) (d : Route725.Chart) :=
  (List.finRange 11).flatMap (fastAngleV a d) ++ rows725.flatMap (fastAngleE a d)
theorem fastChargeAnglesE : @fastChargeAngles = @chargeAngles := by
  unfold fastChargeAngles chargeAngles; rw [fastAngleVE, fastAngleEE]
def fastWrite (a : Plan) (g : SheetWave76725.CheckedGroup) (i : ℕ) : Assembly :=
  ⟨fastRoute a.frame, a.den, a.columns, fastChargeAngles a.numbers g.chart,
   signedAim (atEntry i) :: a.change.map fastArm⟩
theorem fastWriteE : @fastWrite = @Plan.write := by
  unfold fastWrite Plan.write; rw [fastRouteE, fastArmE, fastChargeAnglesE]
open Project
def fastSites (a b c : ℕ) : Vec :=
  (List.finRange 11).flatMap fun i => (List.finRange 11).flatMap fun j =>
    (List.finRange 11).flatMap fun k =>
    if i ≠ j ∧ i ≠ k ∧ j ≠ k then [(compress (tripleWord i j k a b c),1)] else []
theorem fastSitesE : @fastSites = @Project.sites := by
  unfold fastSites Project.sites; rw [compressE]
def fastPayoff (v : ℤ) (d a b c : ℕ) : Arm := (990*d,scaleVec v (onePass (fastSites a b c)))
theorem fastPayoffE : @fastPayoff = @Project.payoff := by
  unfold fastPayoff Project.payoff; rw [fastSitesE]
open Market
def fastBill : Market.Order → Market.Line
  | .invoice v d => { localRows := [one v d], triRows := [one (-v) d] }
  | .normalize v d => { muRows := [joint v d], triRows := [one (-(v*Average.A)) d] }
  | .convert v d k => { muRows := polar v d k, triRows := [one (-v) d k] }
  | .pair v d k => { localRows := [Average.sendTie k v d], muRows := [one (-v) d k] }
  | .triple v d a b c =>
    if a+b+c ≤ 16 then { localRows := [fastPayoff v d a b c],
                          triRows := [Project.rebate (-v) d a b c] } else {}
theorem fastBillE : @fastBill = @Market.bill := by
  funext a; cases a <;> simp only [fastBill,Market.bill,fastPayoffE]
def fastJoined (xs : List Market.Order) : Market.Line :=
  ⟨xs.flatMap (fun i => (fastBill i).localRows), xs.flatMap (fun i => (fastBill i).muRows),
    xs.flatMap (fun i => (fastBill i).triRows)⟩
theorem fastJoinedE : @fastJoined = @Market.joined := by
  unfold fastJoined Market.joined; rw [fastBillE]
def fastPosted (q : Request) := (one q.μFee q.unit :: one q.yFee q.unit ::
  (fastJoined q.moves).localRows)
theorem fastPostedE : @fastPosted = @Market.posted := by
  unfold fastPosted Market.posted; rw [fastJoinedE]
end Direct
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Direct.fastPrefixPlanE
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Direct.fastWriteE
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Direct.fastPostedE
