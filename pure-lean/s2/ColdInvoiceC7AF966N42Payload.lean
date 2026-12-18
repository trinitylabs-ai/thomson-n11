import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF966N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v966 : Nat := laneScratch% 2451213438977
def v967 : Nat := laneScratch% 2451213438978
def v968 : Nat := laneScratch% 2451213438979
def v969 : Nat := laneScratch% 2451213438980
def v970 : Nat := laneScratch% 2451213438981
def v971 : Nat := laneScratch% 2451213438982
def v972 : Nat := laneScratch% 2451213438983
def v973 : Nat := laneScratch% 2451213438984
def v974 : Nat := laneScratch% 2451213438985
def v975 : Nat := laneScratch% 2451213438986
def v976 : Nat := laneScratch% 2451213438987
def v977 : Nat := laneScratch% 2451213438988
def v978 : Nat := laneScratch% 2451213438989
def v979 : Nat := laneScratch% 2451213438990
def v980 : Nat := laneScratch% 2451213438991
def v981 : Nat := laneScratch% 2451213438992
def v982 : Nat := laneScratch% 2451213438993
def v983 : Nat := laneScratch% 2451213438994
def v984 : Nat := laneScratch% 2451213438995
def v985 : Nat := laneScratch% 2451213438996
def v986 : Nat := laneScratch% 2451213438997
def v987 : Nat := laneScratch% 2451213438998
def v988 : Nat := laneScratch% 2451213438999
def v989 : Nat := laneScratch% 2451213439000
def v990 : Nat := laneScratch% 2451213439001
def v991 : Nat := laneScratch% 2451213439002
def v992 : Nat := laneScratch% 2451213439003
def v993 : Nat := laneScratch% 2451213439004
def v994 : Nat := laneScratch% 2451213439005
def v995 : Nat := laneScratch% 2451213439006
def v996 : Nat := laneScratch% 2451213439007
def v997 : Nat := laneScratch% 2451213439008
def v998 : Nat := laneScratch% 2451213439009
def v999 : Nat := laneScratch% 2451213439010
def v1000 : Nat := laneScratch% 2451213439011
def v1001 : Nat := laneScratch% 2451213439012
def v1002 : Nat := laneScratch% 2451213439013
def v1003 : Nat := laneScratch% 2451213439014
def v1004 : Nat := laneScratch% 2451213439015
def v1005 : Nat := laneScratch% 2451213439016
def v1006 : Nat := laneScratch% 2451213439017
def v1007 : Nat := laneScratch% 2451213439018
def r : Triple := ⟨(Int.ofNat (laneScratch% 2451213439019)),(Int.ofNat (laneScratch% 2451213439020)),(Int.ofNat (laneScratch% 2451213439021))⟩
def cols : List Nat := [v966,v967,v968,v969,v970,v971,v972,v973,v974,v975,v976,v977,v978,v979,v980,v981,v982,v983,v984,v985,v986,v987,v988,v989,v990,v991,v992,v993,v994,v995,v996,v997,v998,v999,v1000,v1001,v1002,v1003,v1004,v1005,v1006,v1007]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF966N42
