import EarlyJetLocal00
import EarlyJetLocal01
import EarlyJetLocal02
import EarlyJetLocal03
import EarlyJetLocal04
import EarlyJetLocal05
import EarlyJetLocal06
import EarlyJetLocal07
import EarlyJetLocal08
import EarlyJetLocal09
import EarlyJetLocal10
import EarlyJetLocal11
import EarlyJetLocal12
import EarlyJetLocal13
import EarlyJetLocal14
import EarlyJetLocal15
import EarlyJetLocal16
import EarlyJetLocal17
import EarlyJetLocal18
import EarlyJetLocal19
import EarlyJetLocal20
import EarlyJetLocal21
import EarlyJetLocal22
import EarlyJetLocal23
import EarlyJetLocal24
import EarlyJetLocal25
import EarlyJetLocal26
import EarlyJetLocal27
import EarlyJetLocal28
import EarlyJetLocal29
import EarlyJetLocal30
import EarlyJetLocal31
import EarlyJetLocal32
import EarlyJetLocal33
import EarlyJetLocal34
import EarlyJetLocal35
import EarlyJetLocal36
import EarlyJetLocal37
import EarlyJetLocal38
import EarlyJetLocal39
import EarlyJetLocal40
import EarlyJetLocal41
import EarlyJetLocal42
import EarlyJetLocal43
import EarlyJetLocal44
import EarlyJetLocal45
import EarlyJetLocal46
import EarlyJetLocal47
import EarlyJetLocal48
import EarlyJetLocal49
import EarlyJetLocal50
import EarlyJetLocal51
import EarlyJetLocal52
import EarlyJetLocal53
import EarlyJetLocal54

import EarlyJetCompactData
namespace Thomson.EarlyJet.Kro.Tables
open Packet Packed
set_option maxRecDepth 14000
set_option maxHeartbeats 3400000
def get (i j : S) : Hints :=
  ([t1,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t1,t1,t13,t14,t15,t16,t17,t18,t19,t20,t21,t1,t1,t1,t25,t26,t27,t28,t29,t30,t31,t32,t1,t1,t1,t1,t37,t38,t39,t40,t41,t42,t43,t1,t1,t1,t1,t1,t49,t50,t51,t52,t53,t54,t1,t1,t1,t1,t1,t1,t61,t62,t63,t64,t65,t1,t1,t1,t1,t1,t1,t1,t73,t74,t75,t76,t1,t1,t1,t1,t1,t1,t1,t1,t85,t86,t87,t1,t1,t1,t1,t1,t1,t1,t1,t1,t97,t98,t1,t1,t1,t1,t1,t1,t1,t1,t1,t1,t109] : List Hints).getD (11*i.val+j.val) t1

def ok (e : PairRow) := e.i < e.j ∧ Good width (source e.i e.j) (get e.i e.j)
theorem step {a : PairRow} {l : List PairRow} (h : ok a) (hs : ∀ e ∈ l, ok e) :
    ∀ e ∈ a::l, ok e := by
  intro e he
  rcases List.mem_cons.mp he with rfl|hb
  · exact h
  exact hs e hb

theorem tested : ∀ e ∈ data, e.i < e.j ∧ Good width (source e.i e.j) (get e.i e.j) := by
  change ∀ e ∈ data, ok e
  unfold data
  refine step (a:=p1) ⟨by decide,ok1⟩ ?_
  refine step (a:=p2) ⟨by decide,ok2⟩ ?_
  refine step (a:=p3) ⟨by decide,ok3⟩ ?_
  refine step (a:=p4) ⟨by decide,ok4⟩ ?_
  refine step (a:=p5) ⟨by decide,ok5⟩ ?_
  refine step (a:=p6) ⟨by decide,ok6⟩ ?_
  refine step (a:=p7) ⟨by decide,ok7⟩ ?_
  refine step (a:=p8) ⟨by decide,ok8⟩ ?_
  refine step (a:=p9) ⟨by decide,ok9⟩ ?_
  refine step (a:=p10) ⟨by decide,ok10⟩ ?_
  refine step (a:=p13) ⟨by decide,ok13⟩ ?_
  refine step (a:=p14) ⟨by decide,ok14⟩ ?_
  refine step (a:=p15) ⟨by decide,ok15⟩ ?_
  refine step (a:=p16) ⟨by decide,ok16⟩ ?_
  refine step (a:=p17) ⟨by decide,ok17⟩ ?_
  refine step (a:=p18) ⟨by decide,ok18⟩ ?_
  refine step (a:=p19) ⟨by decide,ok19⟩ ?_
  refine step (a:=p20) ⟨by decide,ok20⟩ ?_
  refine step (a:=p21) ⟨by decide,ok21⟩ ?_
  refine step (a:=p25) ⟨by decide,ok25⟩ ?_
  refine step (a:=p26) ⟨by decide,ok26⟩ ?_
  refine step (a:=p27) ⟨by decide,ok27⟩ ?_
  refine step (a:=p28) ⟨by decide,ok28⟩ ?_
  refine step (a:=p29) ⟨by decide,ok29⟩ ?_
  refine step (a:=p30) ⟨by decide,ok30⟩ ?_
  refine step (a:=p31) ⟨by decide,ok31⟩ ?_
  refine step (a:=p32) ⟨by decide,ok32⟩ ?_
  refine step (a:=p37) ⟨by decide,ok37⟩ ?_
  refine step (a:=p38) ⟨by decide,ok38⟩ ?_
  refine step (a:=p39) ⟨by decide,ok39⟩ ?_
  refine step (a:=p40) ⟨by decide,ok40⟩ ?_
  refine step (a:=p41) ⟨by decide,ok41⟩ ?_
  refine step (a:=p42) ⟨by decide,ok42⟩ ?_
  refine step (a:=p43) ⟨by decide,ok43⟩ ?_
  refine step (a:=p49) ⟨by decide,ok49⟩ ?_
  refine step (a:=p50) ⟨by decide,ok50⟩ ?_
  refine step (a:=p51) ⟨by decide,ok51⟩ ?_
  refine step (a:=p52) ⟨by decide,ok52⟩ ?_
  refine step (a:=p53) ⟨by decide,ok53⟩ ?_
  refine step (a:=p54) ⟨by decide,ok54⟩ ?_
  refine step (a:=p61) ⟨by decide,ok61⟩ ?_
  refine step (a:=p62) ⟨by decide,ok62⟩ ?_
  refine step (a:=p63) ⟨by decide,ok63⟩ ?_
  refine step (a:=p64) ⟨by decide,ok64⟩ ?_
  refine step (a:=p65) ⟨by decide,ok65⟩ ?_
  refine step (a:=p73) ⟨by decide,ok73⟩ ?_
  refine step (a:=p74) ⟨by decide,ok74⟩ ?_
  refine step (a:=p75) ⟨by decide,ok75⟩ ?_
  refine step (a:=p76) ⟨by decide,ok76⟩ ?_
  refine step (a:=p85) ⟨by decide,ok85⟩ ?_
  refine step (a:=p86) ⟨by decide,ok86⟩ ?_
  refine step (a:=p87) ⟨by decide,ok87⟩ ?_
  refine step (a:=p97) ⟨by decide,ok97⟩ ?_
  refine step (a:=p98) ⟨by decide,ok98⟩ ?_
  refine step (a:=p109) ⟨by decide,ok109⟩ ?_

  exact fun _ h => (List.not_mem_nil h).elim
end Thomson.EarlyJet.Kro.Tables
