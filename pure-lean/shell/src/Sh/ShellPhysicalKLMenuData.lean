import ShellPhysicalKLMenuGroup00
import ShellPhysicalKLMenuGroup01
import ShellPhysicalKLMenuGroup02
import ShellPhysicalKLMenuGroup03
import ShellPhysicalKLMenuGroup04
import ShellPhysicalKLMenuGroup05
import ShellPhysicalKLMenuGroup06
import ShellPhysicalKLMenuGroup07
import ShellPhysicalKLMenuGroup08
import ShellPhysicalKLMenuGroup09
import ShellPhysicalKLMenuGroup10
namespace Thomson.PackedShell.Stencil
set_option maxRecDepth 10000
set_option maxHeartbeats 9000000
set_option Elab.async false
def menuAux : Nat → Packet
  | 0 => Broad00.packet
  | 1 => Broad01.packet
  | 2 => Broad02.packet
  | 3 => Broad03.packet
  | 4 => Broad04.packet
  | 5 => Broad05.packet
  | 6 => Broad06.packet
  | 7 => Broad07.packet
  | 8 => Broad08.packet
  | 9 => Broad09.packet
  | 10 => Broad10.packet
  | 11 => Broad11.packet
  | 12 => Broad12.packet
  | 13 => Broad13.packet
  | 14 => Broad14.packet
  | 15 => Broad15.packet
  | 16 => Broad16.packet
  | 17 => Broad17.packet
  | 18 => Broad18.packet
  | 19 => Broad19.packet
  | 20 => Broad20.packet
  | 21 => Broad21.packet
  | 22 => Broad22.packet
  | 23 => Broad23.packet
  | 24 => Broad24.packet
  | 25 => Broad25.packet
  | 26 => Broad26.packet
  | 27 => Broad27.packet
  | 28 => Broad28.packet
  | 29 => Broad29.packet
  | 30 => Broad30.packet
  | 31 => Broad31.packet
  | 32 => Broad32.packet
  | 33 => Broad33.packet
  | 34 => Broad34.packet
  | 35 => Broad35.packet
  | 36 => Broad36.packet
  | 37 => Broad37.packet
  | 38 => Broad38.packet
  | 39 => Broad39.packet
  | 40 => Broad40.packet
  | 41 => Broad41.packet
  | 42 => Broad42.packet
  | 43 => Broad43.packet
  | 44 => Broad44.packet
  | 45 => Broad45.packet
  | 46 => Broad46.packet
  | 47 => Broad47.packet
  | 48 => Broad48.packet
  | 49 => Broad49.packet
  | 50 => Broad50.packet
  | 51 => Broad51.packet
  | 52 => Broad52.packet
  | 53 => Broad53.packet
  | _ => Broad54.packet

theorem menuAux_verified : ∀ n : Nat, (menuAux n).test = true
  | 0 => Broad00.clean
  | 1 => Broad01.clean
  | 2 => Broad02.clean
  | 3 => Broad03.clean
  | 4 => Broad04.clean
  | 5 => Broad05.clean
  | 6 => Broad06.clean
  | 7 => Broad07.clean
  | 8 => Broad08.clean
  | 9 => Broad09.clean
  | 10 => Broad10.clean
  | 11 => Broad11.clean
  | 12 => Broad12.clean
  | 13 => Broad13.clean
  | 14 => Broad14.clean
  | 15 => Broad15.clean
  | 16 => Broad16.clean
  | 17 => Broad17.clean
  | 18 => Broad18.clean
  | 19 => Broad19.clean
  | 20 => Broad20.clean
  | 21 => Broad21.clean
  | 22 => Broad22.clean
  | 23 => Broad23.clean
  | 24 => Broad24.clean
  | 25 => Broad25.clean
  | 26 => Broad26.clean
  | 27 => Broad27.clean
  | 28 => Broad28.clean
  | 29 => Broad29.clean
  | 30 => Broad30.clean
  | 31 => Broad31.clean
  | 32 => Broad32.clean
  | 33 => Broad33.clean
  | 34 => Broad34.clean
  | 35 => Broad35.clean
  | 36 => Broad36.clean
  | 37 => Broad37.clean
  | 38 => Broad38.clean
  | 39 => Broad39.clean
  | 40 => Broad40.clean
  | 41 => Broad41.clean
  | 42 => Broad42.clean
  | 43 => Broad43.clean
  | 44 => Broad44.clean
  | 45 => Broad45.clean
  | 46 => Broad46.clean
  | 47 => Broad47.clean
  | 48 => Broad48.clean
  | 49 => Broad49.clean
  | 50 => Broad50.clean
  | 51 => Broad51.clean
  | 52 => Broad52.clean
  | 53 => Broad53.clean
  | _+54 => Broad54.clean
def menu (n : Fin 55) := menuAux n.val
theorem menu_test (n : Fin 55) : (menu n).test = true := menuAux_verified n.val
#print axioms menu_test
end Thomson.PackedShell.Stencil
