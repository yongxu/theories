import Init

namespace WenCone.tier5_emergence_master
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def Not : (∀ (x0 : (Sort 0)), (Sort 0)) :=
  (fun (x0 : (Sort 0)) => (∀ (x1 : x0), @False))

def false_elim.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : @False), x0)) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : @False) => (@False.rec.{u0} (fun (x2 : @False) => x0) x1)))

inductive True : (Sort 0) where
  | intro : @True

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

theorem eq_subst.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x2 x3)), (∀ (x5 : (x1 x2)), (x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (∀ (x1 : x0), (Sort 0))) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x2 x3)) => (fun (x5 : (x1 x2)) => (@Eq.rec.{0, u0} x0 x2 (fun (x6 : x0) => (fun (x7 : (@Eq.{u0} x0 x2 x6)) => (x1 x6))) x5 x3 x4)))))))

theorem eq_symm.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : (@Eq.{u0} x0 x1 x2)), (@Eq.{u0} x0 x2 x1))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : (@Eq.{u0} x0 x1 x2)) => (@eq_subst.{u0} x0 (fun (x4 : x0) => (@Eq.{u0} x0 x4 x1)) x1 x2 x3 (@Eq.refl.{u0} x0 x1))))))

theorem eq_trans.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x1 x2)), (∀ (x5 : (@Eq.{u0} x0 x2 x3)), (@Eq.{u0} x0 x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x1 x2)) => (fun (x5 : (@Eq.{u0} x0 x2 x3)) => (@eq_subst.{u0} x0 (fun (x6 : x0) => (@Eq.{u0} x0 x1 x6)) x2 x3 x5 x4)))))))

theorem eq_congr_arg.{u0, u1} : (∀ (x0 : (Sort u0)), (∀ (x1 : (Sort u1)), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : (@Eq.{u0} x0 x3 x4)), (@Eq.{u1} x1 (x2 x3) (x2 x4)))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (Sort u1)) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : (@Eq.{u0} x0 x3 x4)) => (@eq_subst.{u0} x0 (fun (x6 : x0) => (@Eq.{u1} x1 (x2 x3) (x2 x6))) x3 x4 x5 (@Eq.refl.{u1} x1 (x2 x3)))))))))

theorem eq_congr_arg2.{u0, u1, u2} : (∀ (x0 : (Sort u0)), (∀ (x1 : (Sort u1)), (∀ (x2 : (Sort u2)), (∀ (x3 : (∀ (x3 : x0), (∀ (x4 : x1), x2))), (∀ (x4 : x0), (∀ (x5 : x0), (∀ (x6 : x1), (∀ (x7 : x1), (∀ (x8 : (@Eq.{u0} x0 x4 x5)), (∀ (x9 : (@Eq.{u1} x1 x6 x7)), (@Eq.{u2} x2 (x3 x4 x6) (x3 x5 x7)))))))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (Sort u1)) => (fun (x2 : (Sort u2)) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x1), x2))) => (fun (x4 : x0) => (fun (x5 : x0) => (fun (x6 : x1) => (fun (x7 : x1) => (fun (x8 : (@Eq.{u0} x0 x4 x5)) => (fun (x9 : (@Eq.{u1} x1 x6 x7)) => (@eq_trans.{u2} x2 (x3 x4 x6) (x3 x5 x6) (x3 x5 x7) (@eq_congr_arg.{u0, u2} x0 x2 (fun (x10 : x0) => (x3 x10 x6)) x4 x5 x8) (@eq_congr_arg.{u1, u2} x1 x2 (x3 x5) x6 x7 x9))))))))))))

inductive Bool : (Sort ((0) + 1)) where
  | true : @Bool
  | false : @Bool

def bool_is_true : (∀ (x0 : @Bool), (Sort 0)) :=
  (fun (x0 : @Bool) => (@Bool.rec.{((0) + 1)} (fun (x1 : @Bool) => (Sort 0)) @True @False x0))

theorem true_ne_false : (@Not (@Eq.{((0) + 1)} @Bool @Bool.true @Bool.false)) :=
  (fun (x0 : (@Eq.{((0) + 1)} @Bool @Bool.true @Bool.false)) => (@eq_subst.{((0) + 1)} @Bool @bool_is_true @Bool.true @Bool.false x0 @True.intro))

inductive And : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | intro : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (∀ (x3 : x1), (@And x0 x1)))))

theorem and_left : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x0))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x0) (fun (x3 : x0) => (fun (x4 : x1) => x3)) x2))))

theorem and_right : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x1))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x1) (fun (x3 : x0) => (fun (x4 : x1) => x4)) x2))))

inductive Exists.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (Sort 0))) where
  | intro : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : (x1 x2)), (@Exists x0 x1)))))

inductive Nat : (Sort ((0) + 1)) where
  | zero : @Nat
  | succ : (∀ (x0 : @Nat), @Nat)

def add : (∀ (x0 : @Nat), (∀ (x1 : @Nat), @Nat)) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (@Nat.rec.{((0) + 1)} (fun (x2 : @Nat) => @Nat) x1 (fun (x2 : @Nat) => (fun (x3 : @Nat) => (@Nat.succ x3))) x0)))

def mul : (∀ (x0 : @Nat), (∀ (x1 : @Nat), @Nat)) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (@Nat.rec.{((0) + 1)} (fun (x2 : @Nat) => @Nat) @Nat.zero (fun (x2 : @Nat) => (fun (x3 : @Nat) => (@add x1 x3))) x0)))

def nat_is_succ : (∀ (x0 : @Nat), (Sort 0)) :=
  (fun (x0 : @Nat) => (@Nat.rec.{((0) + 1)} (fun (x1 : @Nat) => (Sort 0)) @False (fun (x1 : @Nat) => (fun (x2 : (Sort 0)) => @True)) x0))

theorem succ_ne_zero : (∀ (x0 : @Nat), (@Not (@Eq.{((0) + 1)} @Nat (@Nat.succ x0) @Nat.zero))) :=
  (fun (x0 : @Nat) => (fun (x1 : (@Eq.{((0) + 1)} @Nat (@Nat.succ x0) @Nat.zero)) => (@eq_subst.{((0) + 1)} @Nat @nat_is_succ (@Nat.succ x0) @Nat.zero x1 @True.intro)))

def nat_pred : (∀ (x0 : @Nat), @Nat) :=
  (fun (x0 : @Nat) => (@Nat.rec.{((0) + 1)} (fun (x1 : @Nat) => @Nat) @Nat.zero (fun (x1 : @Nat) => (fun (x2 : @Nat) => x1)) x0))

theorem succ_inj : (∀ (x0 : @Nat), (∀ (x1 : @Nat), (∀ (x2 : (@Eq.{((0) + 1)} @Nat (@Nat.succ x0) (@Nat.succ x1))), (@Eq.{((0) + 1)} @Nat x0 x1)))) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (fun (x2 : (@Eq.{((0) + 1)} @Nat (@Nat.succ x0) (@Nat.succ x1))) => (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Nat @Nat @nat_pred (@Nat.succ x0) (@Nat.succ x1) x2))))

theorem add_zero_right : (∀ (x0 : @Nat), (@Eq.{((0) + 1)} @Nat (@add x0 @Nat.zero) x0)) :=
  (fun (x0 : @Nat) => (@Nat.rec.{0} (fun (x1 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x1 @Nat.zero) x1)) (@Eq.refl.{((0) + 1)} @Nat @Nat.zero) (fun (x1 : @Nat) => (fun (x2 : (@Eq.{((0) + 1)} @Nat (@add x1 @Nat.zero) x1)) => (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Nat @Nat @Nat.succ (@add x1 @Nat.zero) x1 x2))) x0))

theorem add_succ_right : (∀ (x0 : @Nat), (∀ (x1 : @Nat), (@Eq.{((0) + 1)} @Nat (@add x0 (@Nat.succ x1)) (@Nat.succ (@add x0 x1))))) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (@Nat.rec.{0} (fun (x2 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x2 (@Nat.succ x1)) (@Nat.succ (@add x2 x1)))) (@Eq.refl.{((0) + 1)} @Nat (@Nat.succ x1)) (fun (x2 : @Nat) => (fun (x3 : (@Eq.{((0) + 1)} @Nat (@add x2 (@Nat.succ x1)) (@Nat.succ (@add x2 x1)))) => (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Nat @Nat @Nat.succ (@add x2 (@Nat.succ x1)) (@Nat.succ (@add x2 x1)) x3))) x0)))

theorem add_comm : (∀ (x0 : @Nat), (∀ (x1 : @Nat), (@Eq.{((0) + 1)} @Nat (@add x0 x1) (@add x1 x0)))) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (@Nat.rec.{0} (fun (x2 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x2 x1) (@add x1 x2))) (@eq_symm.{((0) + 1)} @Nat (@add x1 @Nat.zero) x1 (@add_zero_right x1)) (fun (x2 : @Nat) => (fun (x3 : (@Eq.{((0) + 1)} @Nat (@add x2 x1) (@add x1 x2))) => (@eq_trans.{((0) + 1)} @Nat (@Nat.succ (@add x2 x1)) (@Nat.succ (@add x1 x2)) (@add x1 (@Nat.succ x2)) (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Nat @Nat @Nat.succ (@add x2 x1) (@add x1 x2) x3) (@eq_symm.{((0) + 1)} @Nat (@add x1 (@Nat.succ x2)) (@Nat.succ (@add x1 x2)) (@add_succ_right x1 x2))))) x0)))

theorem add_assoc : (∀ (x0 : @Nat), (∀ (x1 : @Nat), (∀ (x2 : @Nat), (@Eq.{((0) + 1)} @Nat (@add (@add x0 x1) x2) (@add x0 (@add x1 x2)))))) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (fun (x2 : @Nat) => (@Nat.rec.{0} (fun (x3 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add (@add x3 x1) x2) (@add x3 (@add x1 x2)))) (@Eq.refl.{((0) + 1)} @Nat (@add x1 x2)) (fun (x3 : @Nat) => (fun (x4 : (@Eq.{((0) + 1)} @Nat (@add (@add x3 x1) x2) (@add x3 (@add x1 x2)))) => (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Nat @Nat @Nat.succ (@add (@add x3 x1) x2) (@add x3 (@add x1 x2)) x4))) x0))))

theorem add_interchange : (∀ (x0 : @Nat), (∀ (x1 : @Nat), (∀ (x2 : @Nat), (∀ (x3 : @Nat), (@Eq.{((0) + 1)} @Nat (@add (@add x0 x1) (@add x2 x3)) (@add (@add x0 x2) (@add x1 x3))))))) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (fun (x2 : @Nat) => (fun (x3 : @Nat) => (@eq_trans.{((0) + 1)} @Nat (@add (@add x0 x1) (@add x2 x3)) (@add x0 (@add x1 (@add x2 x3))) (@add (@add x0 x2) (@add x1 x3)) (@add_assoc x0 x1 (@add x2 x3)) (@eq_trans.{((0) + 1)} @Nat (@add x0 (@add x1 (@add x2 x3))) (@add x0 (@add x2 (@add x1 x3))) (@add (@add x0 x2) (@add x1 x3)) (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Nat @Nat (@add x0) (@add x1 (@add x2 x3)) (@add x2 (@add x1 x3)) (@eq_trans.{((0) + 1)} @Nat (@add x1 (@add x2 x3)) (@add (@add x1 x2) x3) (@add x2 (@add x1 x3)) (@eq_symm.{((0) + 1)} @Nat (@add (@add x1 x2) x3) (@add x1 (@add x2 x3)) (@add_assoc x1 x2 x3)) (@eq_trans.{((0) + 1)} @Nat (@add (@add x1 x2) x3) (@add (@add x2 x1) x3) (@add x2 (@add x1 x3)) (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Nat @Nat (fun (x4 : @Nat) => (@add x4 x3)) (@add x1 x2) (@add x2 x1) (@add_comm x1 x2)) (@add_assoc x2 x1 x3)))) (@eq_symm.{((0) + 1)} @Nat (@add (@add x0 x2) (@add x1 x3)) (@add x0 (@add x2 (@add x1 x3))) (@add_assoc x0 x2 (@add x1 x3)))))))))

def DLe : (∀ (x0 : @Nat), (∀ (x1 : @Nat), (Sort 0))) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (@Exists.{((0) + 1)} @Nat (fun (x2 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x0 x2) x1)))))

theorem le_refl : (∀ (x0 : @Nat), (@DLe x0 x0)) :=
  (fun (x0 : @Nat) => (@Exists.intro.{((0) + 1)} @Nat (fun (x1 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x0 x1) x0)) @Nat.zero (@add_zero_right x0)))

theorem le_trans : (∀ (x0 : @Nat), (∀ (x1 : @Nat), (∀ (x2 : @Nat), (∀ (x3 : (@DLe x0 x1)), (∀ (x4 : (@DLe x1 x2)), (@DLe x0 x2)))))) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (fun (x2 : @Nat) => (fun (x3 : (@DLe x0 x1)) => (fun (x4 : (@DLe x1 x2)) => (@Exists.rec.{((0) + 1)} @Nat (fun (x5 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x0 x5) x1)) (fun (x5 : (@DLe x0 x1)) => (@DLe x0 x2)) (fun (x5 : @Nat) => (fun (x6 : ((fun (x6 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x0 x6) x1)) x5)) => (@Exists.rec.{((0) + 1)} @Nat (fun (x7 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x1 x7) x2)) (fun (x7 : (@DLe x1 x2)) => (@DLe x0 x2)) (fun (x7 : @Nat) => (fun (x8 : ((fun (x8 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x1 x8) x2)) x7)) => (@Exists.intro.{((0) + 1)} @Nat (fun (x9 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x0 x9) x2)) (@add x5 x7) (@eq_trans.{((0) + 1)} @Nat (@add x0 (@add x5 x7)) (@add (@add x0 x5) x7) x2 (@eq_symm.{((0) + 1)} @Nat (@add (@add x0 x5) x7) (@add x0 (@add x5 x7)) (@add_assoc x0 x5 x7)) (@eq_trans.{((0) + 1)} @Nat (@add (@add x0 x5) x7) (@add x1 x7) x2 (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Nat @Nat (fun (x9 : @Nat) => (@add x9 x7)) (@add x0 x5) x1 x6) x8))))) x4))) x3))))))

theorem le_add_right : (∀ (x0 : @Nat), (∀ (x1 : @Nat), (@DLe x0 (@add x0 x1)))) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (@Exists.intro.{((0) + 1)} @Nat (fun (x2 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x0 x2) (@add x0 x1))) x1 (@Eq.refl.{((0) + 1)} @Nat (@add x0 x1)))))

theorem add_le_add : (∀ (x0 : @Nat), (∀ (x1 : @Nat), (∀ (x2 : @Nat), (∀ (x3 : @Nat), (∀ (x4 : (@DLe x0 x1)), (∀ (x5 : (@DLe x2 x3)), (@DLe (@add x0 x2) (@add x1 x3)))))))) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (fun (x2 : @Nat) => (fun (x3 : @Nat) => (fun (x4 : (@DLe x0 x1)) => (fun (x5 : (@DLe x2 x3)) => (@Exists.rec.{((0) + 1)} @Nat (fun (x6 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x0 x6) x1)) (fun (x6 : (@DLe x0 x1)) => (@DLe (@add x0 x2) (@add x1 x3))) (fun (x6 : @Nat) => (fun (x7 : ((fun (x7 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x0 x7) x1)) x6)) => (@Exists.rec.{((0) + 1)} @Nat (fun (x8 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x2 x8) x3)) (fun (x8 : (@DLe x2 x3)) => (@DLe (@add x0 x2) (@add x1 x3))) (fun (x8 : @Nat) => (fun (x9 : ((fun (x9 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x2 x9) x3)) x8)) => (@Exists.intro.{((0) + 1)} @Nat (fun (x10 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add (@add x0 x2) x10) (@add x1 x3))) (@add x6 x8) (@eq_trans.{((0) + 1)} @Nat (@add (@add x0 x2) (@add x6 x8)) (@add (@add x0 x6) (@add x2 x8)) (@add x1 x3) (@add_interchange x0 x2 x6 x8) (@eq_congr_arg2.{((0) + 1), ((0) + 1), ((0) + 1)} @Nat @Nat @Nat @add (@add x0 x6) x1 (@add x2 x8) x3 x7 x9))))) x5))) x4)))))))

theorem le_zero : (∀ (x0 : @Nat), (@DLe @Nat.zero x0)) :=
  (fun (x0 : @Nat) => (@Exists.intro.{((0) + 1)} @Nat (fun (x1 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add @Nat.zero x1) x0)) x0 (@Eq.refl.{((0) + 1)} @Nat x0)))

theorem not_succ_le_zero : (∀ (x0 : @Nat), (@Not (@DLe (@Nat.succ x0) @Nat.zero))) :=
  (fun (x0 : @Nat) => (fun (x1 : (@DLe (@Nat.succ x0) @Nat.zero)) => (@Exists.rec.{((0) + 1)} @Nat (fun (x2 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add (@Nat.succ x0) x2) @Nat.zero)) (fun (x2 : (@DLe (@Nat.succ x0) @Nat.zero)) => @False) (fun (x2 : @Nat) => (fun (x3 : ((fun (x3 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add (@Nat.succ x0) x3) @Nat.zero)) x2)) => (@succ_ne_zero (@add x0 x2) x3))) x1)))

theorem succ_le_succ : (∀ (x0 : @Nat), (∀ (x1 : @Nat), (∀ (x2 : (@DLe x0 x1)), (@DLe (@Nat.succ x0) (@Nat.succ x1))))) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (fun (x2 : (@DLe x0 x1)) => (@Exists.rec.{((0) + 1)} @Nat (fun (x3 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x0 x3) x1)) (fun (x3 : (@DLe x0 x1)) => (@DLe (@Nat.succ x0) (@Nat.succ x1))) (fun (x3 : @Nat) => (fun (x4 : ((fun (x4 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x0 x4) x1)) x3)) => (@Exists.intro.{((0) + 1)} @Nat (fun (x5 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add (@Nat.succ x0) x5) (@Nat.succ x1))) x3 (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Nat @Nat @Nat.succ (@add x0 x3) x1 x4)))) x2))))

theorem le_of_succ_le_succ : (∀ (x0 : @Nat), (∀ (x1 : @Nat), (∀ (x2 : (@DLe (@Nat.succ x0) (@Nat.succ x1))), (@DLe x0 x1)))) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (fun (x2 : (@DLe (@Nat.succ x0) (@Nat.succ x1))) => (@Exists.rec.{((0) + 1)} @Nat (fun (x3 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add (@Nat.succ x0) x3) (@Nat.succ x1))) (fun (x3 : (@DLe (@Nat.succ x0) (@Nat.succ x1))) => (@DLe x0 x1)) (fun (x3 : @Nat) => (fun (x4 : ((fun (x4 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add (@Nat.succ x0) x4) (@Nat.succ x1))) x3)) => (@Exists.intro.{((0) + 1)} @Nat (fun (x5 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x0 x5) x1)) x3 (@succ_inj (@add x0 x3) x1 x4)))) x2))))

theorem le_of_add_le_add_right : (∀ (x0 : @Nat), (∀ (x1 : @Nat), (∀ (x2 : @Nat), (∀ (x3 : (@DLe (@add x0 x2) (@add x1 x2))), (@DLe x0 x1))))) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (fun (x2 : @Nat) => (fun (x3 : (@DLe (@add x0 x2) (@add x1 x2))) => (@Nat.rec.{0} (fun (x4 : @Nat) => (∀ (x5 : (@DLe (@add x0 x4) (@add x1 x4))), (@DLe x0 x1))) (fun (x4 : (@DLe (@add x0 @Nat.zero) (@add x1 @Nat.zero))) => (@eq_subst.{((0) + 1)} @Nat (fun (x5 : @Nat) => (@DLe x5 x1)) (@add x0 @Nat.zero) x0 (@add_zero_right x0) (@eq_subst.{((0) + 1)} @Nat (fun (x5 : @Nat) => (@DLe (@add x0 @Nat.zero) x5)) (@add x1 @Nat.zero) x1 (@add_zero_right x1) x4))) (fun (x4 : @Nat) => (fun (x5 : (∀ (x5 : (@DLe (@add x0 x4) (@add x1 x4))), (@DLe x0 x1))) => (fun (x6 : (@DLe (@add x0 (@Nat.succ x4)) (@add x1 (@Nat.succ x4)))) => (x5 (@le_of_succ_le_succ (@add x0 x4) (@add x1 x4) (@eq_subst.{((0) + 1)} @Nat (fun (x7 : @Nat) => (@DLe x7 (@Nat.succ (@add x1 x4)))) (@add x0 (@Nat.succ x4)) (@Nat.succ (@add x0 x4)) (@add_succ_right x0 x4) (@eq_subst.{((0) + 1)} @Nat (fun (x7 : @Nat) => (@DLe (@add x0 (@Nat.succ x4)) x7)) (@add x1 (@Nat.succ x4)) (@Nat.succ (@add x1 x4)) (@add_succ_right x1 x4) x6))))))) x2 x3)))))

theorem not_succ_le_self : (∀ (x0 : @Nat), (@Not (@DLe (@Nat.succ x0) x0))) :=
  (fun (x0 : @Nat) => (@Nat.rec.{0} (fun (x1 : @Nat) => (@Not (@DLe (@Nat.succ x1) x1))) (@not_succ_le_zero @Nat.zero) (fun (x1 : @Nat) => (fun (x2 : (@Not (@DLe (@Nat.succ x1) x1))) => (fun (x3 : (@DLe (@Nat.succ (@Nat.succ x1)) (@Nat.succ x1))) => (x2 (@le_of_succ_le_succ (@Nat.succ x1) x1 x3))))) x0))

theorem mul_le_mul_left : (∀ (x0 : @Nat), (∀ (x1 : @Nat), (∀ (x2 : @Nat), (∀ (x3 : (@DLe x1 x2)), (@DLe (@mul x0 x1) (@mul x0 x2)))))) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (fun (x2 : @Nat) => (fun (x3 : (@DLe x1 x2)) => (@Nat.rec.{0} (fun (x4 : @Nat) => (@DLe (@mul x4 x1) (@mul x4 x2))) (@le_refl @Nat.zero) (fun (x4 : @Nat) => (fun (x5 : (@DLe (@mul x4 x1) (@mul x4 x2))) => (@add_le_add x1 x2 (@mul x4 x1) (@mul x4 x2) x3 x5))) x0)))))

theorem mul_add_right_dist : (∀ (x0 : @Nat), (∀ (x1 : @Nat), (∀ (x2 : @Nat), (@Eq.{((0) + 1)} @Nat (@mul (@add x0 x1) x2) (@add (@mul x0 x2) (@mul x1 x2)))))) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (fun (x2 : @Nat) => (@Nat.rec.{0} (fun (x3 : @Nat) => (@Eq.{((0) + 1)} @Nat (@mul (@add x3 x1) x2) (@add (@mul x3 x2) (@mul x1 x2)))) (@Eq.refl.{((0) + 1)} @Nat (@mul x1 x2)) (fun (x3 : @Nat) => (fun (x4 : (@Eq.{((0) + 1)} @Nat (@mul (@add x3 x1) x2) (@add (@mul x3 x2) (@mul x1 x2)))) => (@eq_trans.{((0) + 1)} @Nat (@add x2 (@mul (@add x3 x1) x2)) (@add x2 (@add (@mul x3 x2) (@mul x1 x2))) (@add (@add x2 (@mul x3 x2)) (@mul x1 x2)) (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Nat @Nat (@add x2) (@mul (@add x3 x1) x2) (@add (@mul x3 x2) (@mul x1 x2)) x4) (@eq_symm.{((0) + 1)} @Nat (@add (@add x2 (@mul x3 x2)) (@mul x1 x2)) (@add x2 (@add (@mul x3 x2) (@mul x1 x2))) (@add_assoc x2 (@mul x3 x2) (@mul x1 x2)))))) x0))))

theorem mul_assoc : (∀ (x0 : @Nat), (∀ (x1 : @Nat), (∀ (x2 : @Nat), (@Eq.{((0) + 1)} @Nat (@mul (@mul x0 x1) x2) (@mul x0 (@mul x1 x2)))))) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (fun (x2 : @Nat) => (@Nat.rec.{0} (fun (x3 : @Nat) => (@Eq.{((0) + 1)} @Nat (@mul (@mul x3 x1) x2) (@mul x3 (@mul x1 x2)))) (@Eq.refl.{((0) + 1)} @Nat @Nat.zero) (fun (x3 : @Nat) => (fun (x4 : (@Eq.{((0) + 1)} @Nat (@mul (@mul x3 x1) x2) (@mul x3 (@mul x1 x2)))) => (@eq_trans.{((0) + 1)} @Nat (@mul (@add x1 (@mul x3 x1)) x2) (@add (@mul x1 x2) (@mul (@mul x3 x1) x2)) (@add (@mul x1 x2) (@mul x3 (@mul x1 x2))) (@mul_add_right_dist x1 (@mul x3 x1) x2) (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Nat @Nat (@add (@mul x1 x2)) (@mul (@mul x3 x1) x2) (@mul x3 (@mul x1 x2)) x4)))) x0))))

inductive OrderedScale.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (Sort ((u0) + 1))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (∀ (x2 : x0), (∀ (x3 : x0), x0))), (∀ (x3 : (∀ (x3 : x0), (∀ (x4 : x0), (Sort 0)))), (∀ (x4 : x0), (∀ (x5 : (∀ (x5 : x0), (x3 x5 x5))), (∀ (x6 : (∀ (x6 : x0), (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : (x3 x6 x7)), (∀ (x10 : (x3 x7 x8)), (x3 x6 x8))))))), (∀ (x7 : (∀ (x7 : x0), (@Eq.{((u0) + 1)} x0 (x2 x1 x7) x7))), (∀ (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x2 x8 x1) x8))), (∀ (x9 : (∀ (x9 : x0), (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : (x3 x9 x10)), (∀ (x14 : (x3 x11 x12)), (x3 (x2 x9 x11) (x2 x10 x12))))))))), (@OrderedScale x0)))))))))))

def scale_zero.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), x0)) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{((u0) + 1), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => x0) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x2))))))))) x1)))

def scale_add.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), x0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{((u0) + 1), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => (∀ (x3 : x0), (∀ (x4 : x0), x0))) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x3))))))))) x1)))

def scale_le.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{(imax ((u0) + 1) (max ((u0) + 1) ((0) + 1))), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => (∀ (x3 : x0), (∀ (x4 : x0), (Sort 0)))) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x4))))))))) x1)))

def scale_unit_one.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), x0)) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{((u0) + 1), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => x0) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x5))))))))) x1)))

def RightCancellative.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (Sort 0))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : (@scale_le.{u0} x0 x1 (@scale_add.{u0} x0 x1 x2 x4) (@scale_add.{u0} x0 x1 x3 x4))), (@scale_le.{u0} x0 x1 x2 x3)))))))

def nat_is_ordered_scale : (@OrderedScale.{0} @Nat) :=
  (@OrderedScale.mk.{0} @Nat @Nat.zero @add @DLe (@Nat.succ @Nat.zero) @le_refl @le_trans (fun (x0 : @Nat) => (@Eq.refl.{((0) + 1)} @Nat x0)) @add_zero_right @add_le_add)

theorem nat_scale_satisfies_laws : (@And (@RightCancellative.{0} @Nat @nat_is_ordered_scale) (@Eq.{((0) + 1)} @Nat (@scale_unit_one.{0} @Nat @nat_is_ordered_scale) (@Nat.succ @Nat.zero))) :=
  (@And.intro (@RightCancellative.{0} @Nat @nat_is_ordered_scale) (@Eq.{((0) + 1)} @Nat (@scale_unit_one.{0} @Nat @nat_is_ordered_scale) (@Nat.succ @Nat.zero)) @le_of_add_le_add_right (@Eq.refl.{((0) + 1)} @Nat (@Nat.succ @Nat.zero)))

def Box.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : x0), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : x0) => (∀ (x4 : x0), (∀ (x5 : (x1 x3 x4)), (x2 x4)))))))

def Closed.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (∀ (x3 : x0), (∀ (x4 : (x2 x3)), (@Box.{u0} x0 x1 x2 x3))))))

inductive HeytingFive : (Sort ((0) + 1)) where
  | bot : @HeytingFive
  | left : @HeytingFive
  | right : @HeytingFive
  | mid : @HeytingFive
  | top : @HeytingFive

def h5_join : (∀ (x0 : @HeytingFive), (∀ (x1 : @HeytingFive), @HeytingFive)) :=
  (fun (x0 : @HeytingFive) => (fun (x1 : @HeytingFive) => (@HeytingFive.rec.{((0) + 1)} (fun (x2 : @HeytingFive) => @HeytingFive) x1 (@HeytingFive.rec.{((0) + 1)} (fun (x2 : @HeytingFive) => @HeytingFive) @HeytingFive.left @HeytingFive.left @HeytingFive.mid @HeytingFive.mid @HeytingFive.top x1) (@HeytingFive.rec.{((0) + 1)} (fun (x2 : @HeytingFive) => @HeytingFive) @HeytingFive.right @HeytingFive.mid @HeytingFive.right @HeytingFive.mid @HeytingFive.top x1) (@HeytingFive.rec.{((0) + 1)} (fun (x2 : @HeytingFive) => @HeytingFive) @HeytingFive.mid @HeytingFive.mid @HeytingFive.mid @HeytingFive.mid @HeytingFive.top x1) @HeytingFive.top x0)))

def h5_not_mid_prop : (∀ (x0 : @HeytingFive), (Sort 0)) :=
  (fun (x0 : @HeytingFive) => (@HeytingFive.rec.{((0) + 1)} (fun (x1 : @HeytingFive) => (Sort 0)) @True @True @True @False @True x0))

def H5Sub : (∀ (x0 : @HeytingFive), (Sort 0)) :=
  (fun (x0 : @HeytingFive) => (@Not (@Eq.{((0) + 1)} @HeytingFive x0 @HeytingFive.mid)))

theorem h5_sub_of_not_mid : (∀ (x0 : @HeytingFive), (∀ (x1 : (@h5_not_mid_prop x0)), (@H5Sub x0))) :=
  (fun (x0 : @HeytingFive) => (fun (x1 : (@h5_not_mid_prop x0)) => (fun (x2 : (@Eq.{((0) + 1)} @HeytingFive x0 @HeytingFive.mid)) => (@eq_subst.{((0) + 1)} @HeytingFive @h5_not_mid_prop x0 @HeytingFive.mid x2 x1))))

theorem h5_join_escapes : (@And (@H5Sub @HeytingFive.left) (@And (@H5Sub @HeytingFive.right) (@And (@Eq.{((0) + 1)} @HeytingFive (@h5_join @HeytingFive.left @HeytingFive.right) @HeytingFive.mid) (@Not (@H5Sub (@h5_join @HeytingFive.left @HeytingFive.right)))))) :=
  (@And.intro (@H5Sub @HeytingFive.left) (@And (@H5Sub @HeytingFive.right) (@And (@Eq.{((0) + 1)} @HeytingFive (@h5_join @HeytingFive.left @HeytingFive.right) @HeytingFive.mid) (@Not (@H5Sub (@h5_join @HeytingFive.left @HeytingFive.right))))) (@h5_sub_of_not_mid @HeytingFive.left @True.intro) (@And.intro (@H5Sub @HeytingFive.right) (@And (@Eq.{((0) + 1)} @HeytingFive (@h5_join @HeytingFive.left @HeytingFive.right) @HeytingFive.mid) (@Not (@H5Sub (@h5_join @HeytingFive.left @HeytingFive.right)))) (@h5_sub_of_not_mid @HeytingFive.right @True.intro) (@And.intro (@Eq.{((0) + 1)} @HeytingFive (@h5_join @HeytingFive.left @HeytingFive.right) @HeytingFive.mid) (@Not (@H5Sub (@h5_join @HeytingFive.left @HeytingFive.right))) (@Eq.refl.{((0) + 1)} @HeytingFive @HeytingFive.mid) (fun (x0 : (@H5Sub (@h5_join @HeytingFive.left @HeytingFive.right))) => (x0 (@Eq.refl.{((0) + 1)} @HeytingFive @HeytingFive.mid))))))

def PostFixed.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (∀ (x3 : x0), (∀ (x4 : (x2 x3)), (x1 x2 x3))))))

def Gfp.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : x0), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : x0) => (@Exists.{((u0) + 1)} (∀ (x3 : x0), (Sort 0)) (fun (x3 : (∀ (x3 : x0), (Sort 0))) => (@And (@PostFixed.{u0} x0 x1 x3) (x3 x2)))))))

theorem gfp_coind.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : (@PostFixed.{u0} x0 x1 x2)), (∀ (x4 : x0), (∀ (x5 : (x2 x4)), (@Gfp.{u0} x0 x1 x4))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : (@PostFixed.{u0} x0 x1 x2)) => (fun (x4 : x0) => (fun (x5 : (x2 x4)) => (@Exists.intro.{((u0) + 1)} (∀ (x6 : x0), (Sort 0)) (fun (x6 : (∀ (x6 : x0), (Sort 0))) => (@And (@PostFixed.{u0} x0 x1 x6) (x6 x4))) x2 (@And.intro (@PostFixed.{u0} x0 x1 x2) (x2 x4) x3 x5))))))))

def guardBoxOp.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (∀ (x4 : x0), (Sort 0)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : (∀ (x3 : x0), (Sort 0))) => (fun (x4 : x0) => (@And (x2 x4) (@Box.{u0} x0 x1 x3 x4)))))))

theorem closed_implies_gfp.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (∀ (x4 : (∀ (x4 : x0), (∀ (x5 : (x3 x4)), (x2 x4)))), (∀ (x5 : (@Closed.{u0} x0 x1 x3)), (∀ (x6 : x0), (∀ (x7 : (x3 x6)), (@Gfp.{u0} x0 (@guardBoxOp.{u0} x0 x1 x2) x6))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : (∀ (x3 : x0), (Sort 0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : (x3 x4)), (x2 x4)))) => (fun (x5 : (@Closed.{u0} x0 x1 x3)) => (fun (x6 : x0) => (fun (x7 : (x3 x6)) => (@gfp_coind.{u0} x0 (@guardBoxOp.{u0} x0 x1 x2) x3 (fun (x8 : x0) => (fun (x9 : (x3 x8)) => (@And.intro (x2 x8) (@Box.{u0} x0 x1 x3 x8) (x4 x8 x9) (x5 x8 x9)))) x6 x7)))))))))

inductive Lv3 : (Sort ((0) + 1)) where
  | low : @Lv3
  | mid : @Lv3
  | high : @Lv3

def lv3_le_b : (∀ (x0 : @Lv3), (∀ (x1 : @Lv3), @Bool)) :=
  (fun (x0 : @Lv3) => (fun (x1 : @Lv3) => (@Lv3.rec.{((0) + 1)} (fun (x2 : @Lv3) => @Bool) @Bool.true (@Lv3.rec.{((0) + 1)} (fun (x2 : @Lv3) => @Bool) @Bool.false @Bool.true @Bool.true x1) (@Lv3.rec.{((0) + 1)} (fun (x2 : @Lv3) => @Bool) @Bool.false @Bool.false @Bool.true x1) x0)))

def lv3_le : (∀ (x0 : @Lv3), (∀ (x1 : @Lv3), (Sort 0))) :=
  (fun (x0 : @Lv3) => (fun (x1 : @Lv3) => (@Eq.{((0) + 1)} @Bool (@lv3_le_b x0 x1) @Bool.true)))

def lv3_sat_add : (∀ (x0 : @Lv3), (∀ (x1 : @Lv3), @Lv3)) :=
  (fun (x0 : @Lv3) => (fun (x1 : @Lv3) => (@Lv3.rec.{((0) + 1)} (fun (x2 : @Lv3) => @Lv3) x1 (@Lv3.rec.{((0) + 1)} (fun (x2 : @Lv3) => @Lv3) @Lv3.mid @Lv3.high @Lv3.high x1) @Lv3.high x0)))

def lv3_max : (∀ (x0 : @Lv3), (∀ (x1 : @Lv3), @Lv3)) :=
  (fun (x0 : @Lv3) => (fun (x1 : @Lv3) => (@Lv3.rec.{((0) + 1)} (fun (x2 : @Lv3) => @Lv3) x1 (@Lv3.rec.{((0) + 1)} (fun (x2 : @Lv3) => @Lv3) @Lv3.mid @Lv3.mid @Lv3.high x1) @Lv3.high x0)))

theorem lv3_le_refl : (∀ (x0 : @Lv3), (@lv3_le x0 x0)) :=
  (fun (x0 : @Lv3) => (@Lv3.rec.{0} (fun (x1 : @Lv3) => (@lv3_le x1 x1)) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) x0))

theorem lv3_le_trans : (∀ (x0 : @Lv3), (∀ (x1 : @Lv3), (∀ (x2 : @Lv3), (∀ (x3 : (@lv3_le x0 x1)), (∀ (x4 : (@lv3_le x1 x2)), (@lv3_le x0 x2)))))) :=
  (fun (x0 : @Lv3) => (fun (x1 : @Lv3) => (fun (x2 : @Lv3) => (fun (x3 : (@lv3_le x0 x1)) => (fun (x4 : (@lv3_le x1 x2)) => (@Lv3.rec.{0} (fun (x5 : @Lv3) => (∀ (x6 : (@lv3_le x5 x1)), (∀ (x7 : (@lv3_le x1 x2)), (@lv3_le x5 x2)))) (fun (x5 : (@lv3_le @Lv3.low x1)) => (fun (x6 : (@lv3_le x1 x2)) => (@Eq.refl.{((0) + 1)} @Bool @Bool.true))) (@Lv3.rec.{0} (fun (x5 : @Lv3) => (∀ (x6 : (@lv3_le @Lv3.mid x5)), (∀ (x7 : (@lv3_le x5 x2)), (@lv3_le @Lv3.mid x2)))) (fun (x5 : (@lv3_le @Lv3.mid @Lv3.low)) => (fun (x6 : (@lv3_le @Lv3.low x2)) => (@false_elim.{0} (@lv3_le @Lv3.mid x2) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x5))))) (fun (x5 : (@lv3_le @Lv3.mid @Lv3.mid)) => (fun (x6 : (@lv3_le @Lv3.mid x2)) => x6)) (fun (x5 : (@lv3_le @Lv3.mid @Lv3.high)) => (fun (x6 : (@lv3_le @Lv3.high x2)) => (@Lv3.rec.{0} (fun (x7 : @Lv3) => (∀ (x8 : (@lv3_le @Lv3.high x7)), (@lv3_le @Lv3.mid x7))) (fun (x7 : (@lv3_le @Lv3.high @Lv3.low)) => (@false_elim.{0} (@lv3_le @Lv3.mid @Lv3.low) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x7)))) (fun (x7 : (@lv3_le @Lv3.high @Lv3.mid)) => (@false_elim.{0} (@lv3_le @Lv3.mid @Lv3.mid) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x7)))) (fun (x7 : (@lv3_le @Lv3.high @Lv3.high)) => (@Eq.refl.{((0) + 1)} @Bool @Bool.true)) x2 x6))) x1) (@Lv3.rec.{0} (fun (x5 : @Lv3) => (∀ (x6 : (@lv3_le @Lv3.high x5)), (∀ (x7 : (@lv3_le x5 x2)), (@lv3_le @Lv3.high x2)))) (fun (x5 : (@lv3_le @Lv3.high @Lv3.low)) => (fun (x6 : (@lv3_le @Lv3.low x2)) => (@false_elim.{0} (@lv3_le @Lv3.high x2) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x5))))) (fun (x5 : (@lv3_le @Lv3.high @Lv3.mid)) => (fun (x6 : (@lv3_le @Lv3.mid x2)) => (@false_elim.{0} (@lv3_le @Lv3.high x2) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x5))))) (fun (x5 : (@lv3_le @Lv3.high @Lv3.high)) => (fun (x6 : (@lv3_le @Lv3.high x2)) => x6)) x1) x0 x3 x4))))))

theorem lv3_sat_zero_add : (∀ (x0 : @Lv3), (@Eq.{((0) + 1)} @Lv3 (@lv3_sat_add @Lv3.low x0) x0)) :=
  (fun (x0 : @Lv3) => (@Eq.refl.{((0) + 1)} @Lv3 x0))

theorem lv3_sat_add_zero : (∀ (x0 : @Lv3), (@Eq.{((0) + 1)} @Lv3 (@lv3_sat_add x0 @Lv3.low) x0)) :=
  (fun (x0 : @Lv3) => (@Lv3.rec.{0} (fun (x1 : @Lv3) => (@Eq.{((0) + 1)} @Lv3 (@lv3_sat_add x1 @Lv3.low) x1)) (@Eq.refl.{((0) + 1)} @Lv3 @Lv3.low) (@Eq.refl.{((0) + 1)} @Lv3 @Lv3.mid) (@Eq.refl.{((0) + 1)} @Lv3 @Lv3.high) x0))

theorem lv3_max_add_zero : (∀ (x0 : @Lv3), (@Eq.{((0) + 1)} @Lv3 (@lv3_max x0 @Lv3.low) x0)) :=
  (fun (x0 : @Lv3) => (@Lv3.rec.{0} (fun (x1 : @Lv3) => (@Eq.{((0) + 1)} @Lv3 (@lv3_max x1 @Lv3.low) x1)) (@Eq.refl.{((0) + 1)} @Lv3 @Lv3.low) (@Eq.refl.{((0) + 1)} @Lv3 @Lv3.mid) (@Eq.refl.{((0) + 1)} @Lv3 @Lv3.high) x0))

theorem lv3_sat_add_le_add : (∀ (x0 : @Lv3), (∀ (x1 : @Lv3), (∀ (x2 : @Lv3), (∀ (x3 : @Lv3), (∀ (x4 : (@lv3_le x0 x1)), (∀ (x5 : (@lv3_le x2 x3)), (@lv3_le (@lv3_sat_add x0 x2) (@lv3_sat_add x1 x3)))))))) :=
  (fun (x0 : @Lv3) => (fun (x1 : @Lv3) => (fun (x2 : @Lv3) => (fun (x3 : @Lv3) => (fun (x4 : (@lv3_le x0 x1)) => (fun (x5 : (@lv3_le x2 x3)) => (@Lv3.rec.{0} (fun (x6 : @Lv3) => (∀ (x7 : (@lv3_le x6 x1)), (∀ (x8 : (@lv3_le x2 x3)), (@lv3_le (@lv3_sat_add x6 x2) (@lv3_sat_add x1 x3))))) (fun (x6 : (@lv3_le @Lv3.low x1)) => (fun (x7 : (@lv3_le x2 x3)) => (@Lv3.rec.{0} (fun (x8 : @Lv3) => (@lv3_le x2 (@lv3_sat_add x8 x3))) x7 (@Lv3.rec.{0} (fun (x8 : @Lv3) => (∀ (x9 : (@lv3_le x8 x3)), (@lv3_le x8 (@lv3_sat_add @Lv3.mid x3)))) (fun (x8 : (@lv3_le @Lv3.low x3)) => (@Eq.refl.{((0) + 1)} @Bool @Bool.true)) (fun (x8 : (@lv3_le @Lv3.mid x3)) => (@Lv3.rec.{0} (fun (x9 : @Lv3) => (∀ (x10 : (@lv3_le @Lv3.mid x9)), (@lv3_le @Lv3.mid (@lv3_sat_add @Lv3.mid x9)))) (fun (x9 : (@lv3_le @Lv3.mid @Lv3.low)) => (@false_elim.{0} (@lv3_le @Lv3.mid @Lv3.mid) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x9)))) (fun (x9 : (@lv3_le @Lv3.mid @Lv3.mid)) => (@Eq.refl.{((0) + 1)} @Bool @Bool.true)) (fun (x9 : (@lv3_le @Lv3.mid @Lv3.high)) => (@Eq.refl.{((0) + 1)} @Bool @Bool.true)) x3 x8)) (fun (x8 : (@lv3_le @Lv3.high x3)) => (@Lv3.rec.{0} (fun (x9 : @Lv3) => (∀ (x10 : (@lv3_le @Lv3.high x9)), (@lv3_le @Lv3.high (@lv3_sat_add @Lv3.mid x9)))) (fun (x9 : (@lv3_le @Lv3.high @Lv3.low)) => (@false_elim.{0} (@lv3_le @Lv3.high @Lv3.mid) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x9)))) (fun (x9 : (@lv3_le @Lv3.high @Lv3.mid)) => (@false_elim.{0} (@lv3_le @Lv3.high @Lv3.high) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x9)))) (fun (x9 : (@lv3_le @Lv3.high @Lv3.high)) => (@Eq.refl.{((0) + 1)} @Bool @Bool.true)) x3 x8)) x2 x7) (@Lv3.rec.{0} (fun (x8 : @Lv3) => (@lv3_le x8 @Lv3.high)) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) x2) x1))) (fun (x6 : (@lv3_le @Lv3.mid x1)) => (fun (x7 : (@lv3_le x2 x3)) => (@Lv3.rec.{0} (fun (x8 : @Lv3) => (∀ (x9 : (@lv3_le @Lv3.mid x8)), (@lv3_le (@lv3_sat_add @Lv3.mid x2) (@lv3_sat_add x8 x3)))) (fun (x8 : (@lv3_le @Lv3.mid @Lv3.low)) => (@false_elim.{0} (@lv3_le (@lv3_sat_add @Lv3.mid x2) x3) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x8)))) (fun (x8 : (@lv3_le @Lv3.mid @Lv3.mid)) => (@Lv3.rec.{0} (fun (x9 : @Lv3) => (∀ (x10 : (@lv3_le x9 x3)), (@lv3_le (@lv3_sat_add @Lv3.mid x9) (@lv3_sat_add @Lv3.mid x3)))) (fun (x9 : (@lv3_le @Lv3.low x3)) => (@Lv3.rec.{0} (fun (x10 : @Lv3) => (@lv3_le @Lv3.mid (@lv3_sat_add @Lv3.mid x10))) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) x3)) (fun (x9 : (@lv3_le @Lv3.mid x3)) => (@Lv3.rec.{0} (fun (x10 : @Lv3) => (∀ (x11 : (@lv3_le @Lv3.mid x10)), (@lv3_le @Lv3.high (@lv3_sat_add @Lv3.mid x10)))) (fun (x10 : (@lv3_le @Lv3.mid @Lv3.low)) => (@false_elim.{0} (@lv3_le @Lv3.high @Lv3.mid) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x10)))) (fun (x10 : (@lv3_le @Lv3.mid @Lv3.mid)) => (@Eq.refl.{((0) + 1)} @Bool @Bool.true)) (fun (x10 : (@lv3_le @Lv3.mid @Lv3.high)) => (@Eq.refl.{((0) + 1)} @Bool @Bool.true)) x3 x9)) (fun (x9 : (@lv3_le @Lv3.high x3)) => (@Lv3.rec.{0} (fun (x10 : @Lv3) => (∀ (x11 : (@lv3_le @Lv3.high x10)), (@lv3_le @Lv3.high (@lv3_sat_add @Lv3.mid x10)))) (fun (x10 : (@lv3_le @Lv3.high @Lv3.low)) => (@false_elim.{0} (@lv3_le @Lv3.high @Lv3.mid) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x10)))) (fun (x10 : (@lv3_le @Lv3.high @Lv3.mid)) => (@false_elim.{0} (@lv3_le @Lv3.high @Lv3.high) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x10)))) (fun (x10 : (@lv3_le @Lv3.high @Lv3.high)) => (@Eq.refl.{((0) + 1)} @Bool @Bool.true)) x3 x9)) x2 x7)) (fun (x8 : (@lv3_le @Lv3.mid @Lv3.high)) => (@Lv3.rec.{0} (fun (x9 : @Lv3) => (@lv3_le x9 @Lv3.high)) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@lv3_sat_add @Lv3.mid x2))) x1 x6))) (fun (x6 : (@lv3_le @Lv3.high x1)) => (fun (x7 : (@lv3_le x2 x3)) => (@Lv3.rec.{0} (fun (x8 : @Lv3) => (∀ (x9 : (@lv3_le @Lv3.high x8)), (@lv3_le @Lv3.high (@lv3_sat_add x8 x3)))) (fun (x8 : (@lv3_le @Lv3.high @Lv3.low)) => (@false_elim.{0} (@lv3_le @Lv3.high x3) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x8)))) (fun (x8 : (@lv3_le @Lv3.high @Lv3.mid)) => (@false_elim.{0} (@lv3_le @Lv3.high (@lv3_sat_add @Lv3.mid x3)) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x8)))) (fun (x8 : (@lv3_le @Lv3.high @Lv3.high)) => (@Eq.refl.{((0) + 1)} @Bool @Bool.true)) x1 x6))) x0 x4 x5)))))))

theorem lv3_max_le_add : (∀ (x0 : @Lv3), (∀ (x1 : @Lv3), (∀ (x2 : @Lv3), (∀ (x3 : @Lv3), (∀ (x4 : (@lv3_le x0 x1)), (∀ (x5 : (@lv3_le x2 x3)), (@lv3_le (@lv3_max x0 x2) (@lv3_max x1 x3)))))))) :=
  (fun (x0 : @Lv3) => (fun (x1 : @Lv3) => (fun (x2 : @Lv3) => (fun (x3 : @Lv3) => (fun (x4 : (@lv3_le x0 x1)) => (fun (x5 : (@lv3_le x2 x3)) => (@Lv3.rec.{0} (fun (x6 : @Lv3) => (∀ (x7 : (@lv3_le x6 x1)), (∀ (x8 : (@lv3_le x2 x3)), (@lv3_le (@lv3_max x6 x2) (@lv3_max x1 x3))))) (fun (x6 : (@lv3_le @Lv3.low x1)) => (fun (x7 : (@lv3_le x2 x3)) => (@Lv3.rec.{0} (fun (x8 : @Lv3) => (@lv3_le x2 (@lv3_max x8 x3))) x7 (@Lv3.rec.{0} (fun (x8 : @Lv3) => (∀ (x9 : (@lv3_le x8 x3)), (@lv3_le x8 (@lv3_max @Lv3.mid x3)))) (fun (x8 : (@lv3_le @Lv3.low x3)) => (@Eq.refl.{((0) + 1)} @Bool @Bool.true)) (fun (x8 : (@lv3_le @Lv3.mid x3)) => (@Lv3.rec.{0} (fun (x9 : @Lv3) => (@lv3_le @Lv3.mid (@lv3_max @Lv3.mid x9))) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) x3)) (fun (x8 : (@lv3_le @Lv3.high x3)) => (@Lv3.rec.{0} (fun (x9 : @Lv3) => (∀ (x10 : (@lv3_le @Lv3.high x9)), (@lv3_le @Lv3.high (@lv3_max @Lv3.mid x9)))) (fun (x9 : (@lv3_le @Lv3.high @Lv3.low)) => (@false_elim.{0} (@lv3_le @Lv3.high @Lv3.mid) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x9)))) (fun (x9 : (@lv3_le @Lv3.high @Lv3.mid)) => (@false_elim.{0} (@lv3_le @Lv3.high @Lv3.mid) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x9)))) (fun (x9 : (@lv3_le @Lv3.high @Lv3.high)) => (@Eq.refl.{((0) + 1)} @Bool @Bool.true)) x3 x8)) x2 x7) (@Lv3.rec.{0} (fun (x8 : @Lv3) => (@lv3_le x8 @Lv3.high)) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) x2) x1))) (fun (x6 : (@lv3_le @Lv3.mid x1)) => (fun (x7 : (@lv3_le x2 x3)) => (@Lv3.rec.{0} (fun (x8 : @Lv3) => (∀ (x9 : (@lv3_le @Lv3.mid x8)), (@lv3_le (@lv3_max @Lv3.mid x2) (@lv3_max x8 x3)))) (fun (x8 : (@lv3_le @Lv3.mid @Lv3.low)) => (@false_elim.{0} (@lv3_le (@lv3_max @Lv3.mid x2) x3) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x8)))) (fun (x8 : (@lv3_le @Lv3.mid @Lv3.mid)) => (@Lv3.rec.{0} (fun (x9 : @Lv3) => (∀ (x10 : (@lv3_le x9 x3)), (@lv3_le (@lv3_max @Lv3.mid x9) (@lv3_max @Lv3.mid x3)))) (fun (x9 : (@lv3_le @Lv3.low x3)) => (@Lv3.rec.{0} (fun (x10 : @Lv3) => (@lv3_le @Lv3.mid (@lv3_max @Lv3.mid x10))) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) x3)) (fun (x9 : (@lv3_le @Lv3.mid x3)) => (@Lv3.rec.{0} (fun (x10 : @Lv3) => (@lv3_le @Lv3.mid (@lv3_max @Lv3.mid x10))) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) x3)) (fun (x9 : (@lv3_le @Lv3.high x3)) => (@Lv3.rec.{0} (fun (x10 : @Lv3) => (∀ (x11 : (@lv3_le @Lv3.high x10)), (@lv3_le @Lv3.high (@lv3_max @Lv3.mid x10)))) (fun (x10 : (@lv3_le @Lv3.high @Lv3.low)) => (@false_elim.{0} (@lv3_le @Lv3.high @Lv3.mid) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x10)))) (fun (x10 : (@lv3_le @Lv3.high @Lv3.mid)) => (@false_elim.{0} (@lv3_le @Lv3.high @Lv3.mid) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x10)))) (fun (x10 : (@lv3_le @Lv3.high @Lv3.high)) => (@Eq.refl.{((0) + 1)} @Bool @Bool.true)) x3 x9)) x2 x7)) (fun (x8 : (@lv3_le @Lv3.mid @Lv3.high)) => (@Lv3.rec.{0} (fun (x9 : @Lv3) => (@lv3_le x9 @Lv3.high)) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@lv3_max @Lv3.mid x2))) x1 x6))) (fun (x6 : (@lv3_le @Lv3.high x1)) => (fun (x7 : (@lv3_le x2 x3)) => (@Lv3.rec.{0} (fun (x8 : @Lv3) => (∀ (x9 : (@lv3_le @Lv3.high x8)), (@lv3_le @Lv3.high (@lv3_max x8 x3)))) (fun (x8 : (@lv3_le @Lv3.high @Lv3.low)) => (@false_elim.{0} (@lv3_le @Lv3.high x3) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x8)))) (fun (x8 : (@lv3_le @Lv3.high @Lv3.mid)) => (@false_elim.{0} (@lv3_le @Lv3.high (@lv3_max @Lv3.mid x3)) (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x8)))) (fun (x8 : (@lv3_le @Lv3.high @Lv3.high)) => (@Eq.refl.{((0) + 1)} @Bool @Bool.true)) x1 x6))) x0 x4 x5)))))))

def lv3_sat_scale : (@OrderedScale.{0} @Lv3) :=
  (@OrderedScale.mk.{0} @Lv3 @Lv3.low @lv3_sat_add @lv3_le @Lv3.mid @lv3_le_refl @lv3_le_trans @lv3_sat_zero_add @lv3_sat_add_zero @lv3_sat_add_le_add)

def lv3_max_scale : (@OrderedScale.{0} @Lv3) :=
  (@OrderedScale.mk.{0} @Lv3 @Lv3.low @lv3_max @lv3_le @Lv3.mid @lv3_le_refl @lv3_le_trans @lv3_sat_zero_add @lv3_max_add_zero @lv3_max_le_add)

theorem scale_add_not_determined_by_order : (@And (@Eq.{((0) + 1)} (∀ (x0 : @Lv3), (∀ (x1 : @Lv3), (Sort 0))) (@scale_le.{0} @Lv3 @lv3_sat_scale) (@scale_le.{0} @Lv3 @lv3_max_scale)) (@And (@Eq.{((0) + 1)} @Lv3 (@scale_zero.{0} @Lv3 @lv3_sat_scale) (@scale_zero.{0} @Lv3 @lv3_max_scale)) (@And (@scale_le.{0} @Lv3 @lv3_max_scale (@scale_add.{0} @Lv3 @lv3_max_scale @Lv3.mid @Lv3.mid) @Lv3.mid) (@Not (@scale_le.{0} @Lv3 @lv3_sat_scale (@scale_add.{0} @Lv3 @lv3_sat_scale @Lv3.mid @Lv3.mid) @Lv3.mid))))) :=
  (@And.intro (@Eq.{((0) + 1)} (∀ (x0 : @Lv3), (∀ (x1 : @Lv3), (Sort 0))) (@scale_le.{0} @Lv3 @lv3_sat_scale) (@scale_le.{0} @Lv3 @lv3_max_scale)) (@And (@Eq.{((0) + 1)} @Lv3 (@scale_zero.{0} @Lv3 @lv3_sat_scale) (@scale_zero.{0} @Lv3 @lv3_max_scale)) (@And (@scale_le.{0} @Lv3 @lv3_max_scale (@scale_add.{0} @Lv3 @lv3_max_scale @Lv3.mid @Lv3.mid) @Lv3.mid) (@Not (@scale_le.{0} @Lv3 @lv3_sat_scale (@scale_add.{0} @Lv3 @lv3_sat_scale @Lv3.mid @Lv3.mid) @Lv3.mid)))) (@Eq.refl.{((0) + 1)} (∀ (x0 : @Lv3), (∀ (x1 : @Lv3), (Sort 0))) @lv3_le) (@And.intro (@Eq.{((0) + 1)} @Lv3 (@scale_zero.{0} @Lv3 @lv3_sat_scale) (@scale_zero.{0} @Lv3 @lv3_max_scale)) (@And (@scale_le.{0} @Lv3 @lv3_max_scale (@scale_add.{0} @Lv3 @lv3_max_scale @Lv3.mid @Lv3.mid) @Lv3.mid) (@Not (@scale_le.{0} @Lv3 @lv3_sat_scale (@scale_add.{0} @Lv3 @lv3_sat_scale @Lv3.mid @Lv3.mid) @Lv3.mid))) (@Eq.refl.{((0) + 1)} @Lv3 @Lv3.low) (@And.intro (@scale_le.{0} @Lv3 @lv3_max_scale (@scale_add.{0} @Lv3 @lv3_max_scale @Lv3.mid @Lv3.mid) @Lv3.mid) (@Not (@scale_le.{0} @Lv3 @lv3_sat_scale (@scale_add.{0} @Lv3 @lv3_sat_scale @Lv3.mid @Lv3.mid) @Lv3.mid)) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (fun (x0 : (@scale_le.{0} @Lv3 @lv3_sat_scale (@scale_add.{0} @Lv3 @lv3_sat_scale @Lv3.mid @Lv3.mid) @Lv3.mid)) => (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x0))))))

def pow2 : (∀ (x0 : @Nat), @Nat) :=
  (fun (x0 : @Nat) => (@Nat.rec.{((0) + 1)} (fun (x1 : @Nat) => @Nat) (@Nat.succ @Nat.zero) (fun (x1 : @Nat) => (fun (x2 : @Nat) => (@add x2 x2))) x0))

theorem pow2_pos : (∀ (x0 : @Nat), (@DLe (@Nat.succ @Nat.zero) (@pow2 x0))) :=
  (fun (x0 : @Nat) => (@Nat.rec.{0} (fun (x1 : @Nat) => (@DLe (@Nat.succ @Nat.zero) (@pow2 x1))) (@le_refl (@Nat.succ @Nat.zero)) (fun (x1 : @Nat) => (fun (x2 : (@DLe (@Nat.succ @Nat.zero) (@pow2 x1))) => (@le_trans (@Nat.succ @Nat.zero) (@pow2 x1) (@add (@pow2 x1) (@pow2 x1)) x2 (@le_add_right (@pow2 x1) (@pow2 x1))))) x0))

theorem lt_pow2 : (∀ (x0 : @Nat), (@DLe (@Nat.succ x0) (@pow2 x0))) :=
  (fun (x0 : @Nat) => (@Nat.rec.{0} (fun (x1 : @Nat) => (@DLe (@Nat.succ x1) (@pow2 x1))) (@le_refl (@Nat.succ @Nat.zero)) (fun (x1 : @Nat) => (fun (x2 : (@DLe (@Nat.succ x1) (@pow2 x1))) => (@add_le_add (@Nat.succ @Nat.zero) (@pow2 x1) (@Nat.succ x1) (@pow2 x1) (@pow2_pos x1) x2))) x0))

def history_at.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (∀ (x2 : x0), (∀ (x3 : x1), x0))), (∀ (x3 : x0), (∀ (x4 : (∀ (x4 : @Nat), x1)), (∀ (x5 : @Nat), x0)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (∀ (x2 : x0), (∀ (x3 : x1), x0))) => (fun (x3 : x0) => (fun (x4 : (∀ (x4 : @Nat), x1)) => (fun (x5 : @Nat) => (@Nat.rec.{((u0) + 1)} (fun (x6 : @Nat) => x0) x3 (fun (x6 : @Nat) => (fun (x7 : x0) => (x2 x7 (x4 x6)))) x5)))))))

theorem two_mul_eq_add : (∀ (x0 : @Nat), (@Eq.{((0) + 1)} @Nat (@mul (@Nat.succ (@Nat.succ @Nat.zero)) x0) (@add x0 x0))) :=
  (fun (x0 : @Nat) => (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Nat @Nat (@add x0) (@add x0 @Nat.zero) x0 (@add_zero_right x0)))

theorem mul_one_right : (∀ (x0 : @Nat), (@Eq.{((0) + 1)} @Nat (@mul x0 (@Nat.succ @Nat.zero)) x0)) :=
  (fun (x0 : @Nat) => (@Nat.rec.{0} (fun (x1 : @Nat) => (@Eq.{((0) + 1)} @Nat (@mul x1 (@Nat.succ @Nat.zero)) x1)) (@Eq.refl.{((0) + 1)} @Nat @Nat.zero) (fun (x1 : @Nat) => (fun (x2 : (@Eq.{((0) + 1)} @Nat (@mul x1 (@Nat.succ @Nat.zero)) x1)) => (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Nat @Nat @Nat.succ (@mul x1 (@Nat.succ @Nat.zero)) x1 x2))) x0))

theorem mul_two_comm : (∀ (x0 : @Nat), (@Eq.{((0) + 1)} @Nat (@mul x0 (@Nat.succ (@Nat.succ @Nat.zero))) (@mul (@Nat.succ (@Nat.succ @Nat.zero)) x0))) :=
  (fun (x0 : @Nat) => (@Nat.rec.{0} (fun (x1 : @Nat) => (@Eq.{((0) + 1)} @Nat (@mul x1 (@Nat.succ (@Nat.succ @Nat.zero))) (@mul (@Nat.succ (@Nat.succ @Nat.zero)) x1))) (@Eq.refl.{((0) + 1)} @Nat @Nat.zero) (fun (x1 : @Nat) => (fun (x2 : (@Eq.{((0) + 1)} @Nat (@mul x1 (@Nat.succ (@Nat.succ @Nat.zero))) (@mul (@Nat.succ (@Nat.succ @Nat.zero)) x1))) => (@eq_trans.{((0) + 1)} @Nat (@add (@Nat.succ (@Nat.succ @Nat.zero)) (@mul x1 (@Nat.succ (@Nat.succ @Nat.zero)))) (@Nat.succ (@Nat.succ (@add x1 (@add x1 @Nat.zero)))) (@add (@Nat.succ x1) (@add (@Nat.succ x1) @Nat.zero)) (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Nat @Nat (@add (@Nat.succ (@Nat.succ @Nat.zero))) (@mul x1 (@Nat.succ (@Nat.succ @Nat.zero))) (@add x1 (@add x1 @Nat.zero)) x2) (@eq_trans.{((0) + 1)} @Nat (@Nat.succ (@Nat.succ (@add x1 (@add x1 @Nat.zero)))) (@Nat.succ (@add x1 (@Nat.succ (@add x1 @Nat.zero)))) (@add (@Nat.succ x1) (@add (@Nat.succ x1) @Nat.zero)) (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Nat @Nat @Nat.succ (@Nat.succ (@add x1 (@add x1 @Nat.zero))) (@add x1 (@Nat.succ (@add x1 @Nat.zero))) (@eq_symm.{((0) + 1)} @Nat (@add x1 (@Nat.succ (@add x1 @Nat.zero))) (@Nat.succ (@add x1 (@add x1 @Nat.zero))) (@add_succ_right x1 (@add x1 @Nat.zero)))) (@Eq.refl.{((0) + 1)} @Nat (@add (@Nat.succ x1) (@add (@Nat.succ x1) @Nat.zero))))))) x0))

theorem pure_chain_pow2_le : (∀ (x0 : (∀ (x0 : @Nat), @Nat)), (∀ (x1 : (∀ (x1 : @Nat), (@DLe (@mul (@Nat.succ (@Nat.succ @Nat.zero)) (x0 x1)) x1))), (∀ (x2 : @Nat), (∀ (x3 : @Nat), (@DLe (@mul (@pow2 x3) (@history_at.{0, 0} @Nat @Bool (fun (x4 : @Nat) => (fun (x5 : @Bool) => (x0 x4))) x2 (fun (x4 : @Nat) => @Bool.true) x3)) x2))))) :=
  (fun (x0 : (∀ (x0 : @Nat), @Nat)) => (fun (x1 : (∀ (x1 : @Nat), (@DLe (@mul (@Nat.succ (@Nat.succ @Nat.zero)) (x0 x1)) x1))) => (fun (x2 : @Nat) => (fun (x3 : @Nat) => (@Nat.rec.{0} (fun (x4 : @Nat) => (@DLe (@mul (@pow2 x4) (@history_at.{0, 0} @Nat @Bool (fun (x5 : @Nat) => (fun (x6 : @Bool) => (x0 x5))) x2 (fun (x5 : @Nat) => @Bool.true) x4)) x2)) (@eq_subst.{((0) + 1)} @Nat (fun (x4 : @Nat) => (@DLe x4 x2)) x2 (@add x2 @Nat.zero) (@eq_symm.{((0) + 1)} @Nat (@add x2 @Nat.zero) x2 (@add_zero_right x2)) (@le_refl x2)) (fun (x4 : @Nat) => (fun (x5 : (@DLe (@mul (@pow2 x4) (@history_at.{0, 0} @Nat @Bool (fun (x5 : @Nat) => (fun (x6 : @Bool) => (x0 x5))) x2 (fun (x5 : @Nat) => @Bool.true) x4)) x2)) => (let x6 : @Nat := (@history_at.{0, 0} @Nat @Bool (fun (x6 : @Nat) => (fun (x7 : @Bool) => (x0 x6))) x2 (fun (x6 : @Nat) => @Bool.true) x4); (@eq_subst.{((0) + 1)} @Nat (fun (x7 : @Nat) => (@DLe x7 x2)) (@mul (@pow2 x4) (@mul (@Nat.succ (@Nat.succ @Nat.zero)) (x0 x6))) (@mul (@add (@pow2 x4) (@pow2 x4)) (x0 x6)) (@eq_trans.{((0) + 1)} @Nat (@mul (@pow2 x4) (@mul (@Nat.succ (@Nat.succ @Nat.zero)) (x0 x6))) (@mul (@mul (@pow2 x4) (@Nat.succ (@Nat.succ @Nat.zero))) (x0 x6)) (@mul (@add (@pow2 x4) (@pow2 x4)) (x0 x6)) (@eq_symm.{((0) + 1)} @Nat (@mul (@mul (@pow2 x4) (@Nat.succ (@Nat.succ @Nat.zero))) (x0 x6)) (@mul (@pow2 x4) (@mul (@Nat.succ (@Nat.succ @Nat.zero)) (x0 x6))) (@mul_assoc (@pow2 x4) (@Nat.succ (@Nat.succ @Nat.zero)) (x0 x6))) (@eq_trans.{((0) + 1)} @Nat (@mul (@mul (@pow2 x4) (@Nat.succ (@Nat.succ @Nat.zero))) (x0 x6)) (@mul (@add (@pow2 x4) (@pow2 x4)) (x0 x6)) (@mul (@add (@pow2 x4) (@pow2 x4)) (x0 x6)) (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Nat @Nat (fun (x7 : @Nat) => (@mul x7 (x0 x6))) (@mul (@pow2 x4) (@Nat.succ (@Nat.succ @Nat.zero))) (@add (@pow2 x4) (@pow2 x4)) (@eq_trans.{((0) + 1)} @Nat (@mul (@pow2 x4) (@Nat.succ (@Nat.succ @Nat.zero))) (@mul (@Nat.succ (@Nat.succ @Nat.zero)) (@pow2 x4)) (@add (@pow2 x4) (@pow2 x4)) (@mul_two_comm (@pow2 x4)) (@two_mul_eq_add (@pow2 x4)))) (@Eq.refl.{((0) + 1)} @Nat (@mul (@add (@pow2 x4) (@pow2 x4)) (x0 x6))))) (@le_trans (@mul (@pow2 x4) (@mul (@Nat.succ (@Nat.succ @Nat.zero)) (x0 x6))) (@mul (@pow2 x4) x6) x2 (@mul_le_mul_left (@pow2 x4) (@mul (@Nat.succ (@Nat.succ @Nat.zero)) (x0 x6)) x6 (x1 x6)) x5))))) x3)))))

def residual_step : (∀ (x0 : (∀ (x0 : @Nat), (∀ (x1 : @Nat), @Nat))), (∀ (x1 : @Nat), (∀ (x2 : @Nat), @Nat))) :=
  (fun (x0 : (∀ (x0 : @Nat), (∀ (x1 : @Nat), @Nat))) => (fun (x1 : @Nat) => (fun (x2 : @Nat) => (@add x1 (x0 x1 x2)))))

theorem pure_chain_drains_vs_residual_preserves : (∀ (x0 : (∀ (x0 : @Nat), @Nat)), (∀ (x1 : (∀ (x1 : @Nat), (@DLe (@mul (@Nat.succ (@Nat.succ @Nat.zero)) (x0 x1)) x1))), (∀ (x2 : (∀ (x2 : @Nat), (∀ (x3 : @Nat), @Nat))), (∀ (x3 : @Nat), (@And (∀ (x4 : @Nat), (@And (@Eq.{((0) + 1)} @Nat (@history_at.{0, 0} @Nat @Bool (fun (x5 : @Nat) => (fun (x6 : @Bool) => (x0 x5))) x4 (fun (x5 : @Nat) => @Bool.true) x4) @Nat.zero) (@Not (@Gfp.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x5 : @Nat) => (fun (x6 : @Nat) => (@Eq.{((0) + 1)} @Nat x6 (x0 x5)))) (fun (x5 : @Nat) => (@DLe (@Nat.succ @Nat.zero) x5))) x4)))) (@And (@Closed.{0} @Nat (fun (x4 : @Nat) => (fun (x5 : @Nat) => (@Exists.{((0) + 1)} @Nat (fun (x6 : @Nat) => (@Eq.{((0) + 1)} @Nat x5 (@residual_step x2 x4 x6)))))) (fun (x4 : @Nat) => (@DLe x3 x4))) (∀ (x4 : @Nat), (∀ (x5 : (@DLe x3 x4)), (@Gfp.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x6 : @Nat) => (fun (x7 : @Nat) => (@Exists.{((0) + 1)} @Nat (fun (x8 : @Nat) => (@Eq.{((0) + 1)} @Nat x7 (@residual_step x2 x6 x8)))))) (fun (x6 : @Nat) => (@DLe x3 x6))) x4))))))))) :=
  (fun (x0 : (∀ (x0 : @Nat), @Nat)) => (fun (x1 : (∀ (x1 : @Nat), (@DLe (@mul (@Nat.succ (@Nat.succ @Nat.zero)) (x0 x1)) x1))) => (fun (x2 : (∀ (x2 : @Nat), (∀ (x3 : @Nat), @Nat))) => (fun (x3 : @Nat) => (let x4 : (∀ (x4 : @Nat), (∀ (x5 : @Nat), (Sort 0))) := (fun (x4 : @Nat) => (fun (x5 : @Nat) => (@Exists.{((0) + 1)} @Nat (fun (x6 : @Nat) => (@Eq.{((0) + 1)} @Nat x5 (@residual_step x2 x4 x6)))))); (let x5 : (@Closed.{0} @Nat x4 (fun (x5 : @Nat) => (@DLe x3 x5))) := (fun (x5 : @Nat) => (fun (x6 : (@DLe x3 x5)) => (fun (x7 : @Nat) => (fun (x8 : (x4 x5 x7)) => (@Exists.rec.{((0) + 1)} @Nat (fun (x9 : @Nat) => (@Eq.{((0) + 1)} @Nat x7 (@residual_step x2 x5 x9))) (fun (x9 : (x4 x5 x7)) => (@DLe x3 x7)) (fun (x9 : @Nat) => (fun (x10 : ((fun (x10 : @Nat) => (@Eq.{((0) + 1)} @Nat x7 (@residual_step x2 x5 x10))) x9)) => (@eq_subst.{((0) + 1)} @Nat (fun (x11 : @Nat) => (@DLe x3 x11)) (@residual_step x2 x5 x9) x7 (@eq_symm.{((0) + 1)} @Nat x7 (@residual_step x2 x5 x9) x10) (@le_trans x3 x5 (@residual_step x2 x5 x9) x6 (@le_add_right x5 (x2 x5 x9)))))) x8))))); (@And.intro (∀ (x6 : @Nat), (@And (@Eq.{((0) + 1)} @Nat (@history_at.{0, 0} @Nat @Bool (fun (x7 : @Nat) => (fun (x8 : @Bool) => (x0 x7))) x6 (fun (x7 : @Nat) => @Bool.true) x6) @Nat.zero) (@Not (@Gfp.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x7 : @Nat) => (fun (x8 : @Nat) => (@Eq.{((0) + 1)} @Nat x8 (x0 x7)))) (fun (x7 : @Nat) => (@DLe (@Nat.succ @Nat.zero) x7))) x6)))) (@And (@Closed.{0} @Nat x4 (fun (x6 : @Nat) => (@DLe x3 x6))) (∀ (x6 : @Nat), (∀ (x7 : (@DLe x3 x6)), (@Gfp.{0} @Nat (@guardBoxOp.{0} @Nat x4 (fun (x8 : @Nat) => (@DLe x3 x8))) x6)))) (fun (x6 : @Nat) => (let x7 : (@Eq.{((0) + 1)} @Nat (@history_at.{0, 0} @Nat @Bool (fun (x7 : @Nat) => (fun (x8 : @Bool) => (x0 x7))) x6 (fun (x7 : @Nat) => @Bool.true) x6) @Nat.zero) := (@Nat.rec.{0} (fun (x7 : @Nat) => (∀ (x8 : (@Eq.{((0) + 1)} @Nat (@history_at.{0, 0} @Nat @Bool (fun (x8 : @Nat) => (fun (x9 : @Bool) => (x0 x8))) x6 (fun (x8 : @Nat) => @Bool.true) x6) x7)), (@Eq.{((0) + 1)} @Nat x7 @Nat.zero))) (fun (x7 : (@Eq.{((0) + 1)} @Nat (@history_at.{0, 0} @Nat @Bool (fun (x7 : @Nat) => (fun (x8 : @Bool) => (x0 x7))) x6 (fun (x7 : @Nat) => @Bool.true) x6) @Nat.zero)) => (@Eq.refl.{((0) + 1)} @Nat @Nat.zero)) (fun (x7 : @Nat) => (fun (x8 : ((fun (x8 : @Nat) => (∀ (x9 : (@Eq.{((0) + 1)} @Nat (@history_at.{0, 0} @Nat @Bool (fun (x9 : @Nat) => (fun (x10 : @Bool) => (x0 x9))) x6 (fun (x9 : @Nat) => @Bool.true) x6) x8)), (@Eq.{((0) + 1)} @Nat x8 @Nat.zero))) x7)) => (fun (x9 : (@Eq.{((0) + 1)} @Nat (@history_at.{0, 0} @Nat @Bool (fun (x9 : @Nat) => (fun (x10 : @Bool) => (x0 x9))) x6 (fun (x9 : @Nat) => @Bool.true) x6) (@Nat.succ x7))) => (@false_elim.{0} (@Eq.{((0) + 1)} @Nat (@Nat.succ x7) @Nat.zero) (@not_succ_le_self x6 (@le_trans (@Nat.succ x6) (@pow2 x6) x6 (@lt_pow2 x6) (@le_trans (@pow2 x6) (@mul (@pow2 x6) (@Nat.succ x7)) x6 (@eq_subst.{((0) + 1)} @Nat (fun (x10 : @Nat) => (@DLe x10 (@mul (@pow2 x6) (@Nat.succ x7)))) (@mul (@pow2 x6) (@Nat.succ @Nat.zero)) (@pow2 x6) (@mul_one_right (@pow2 x6)) (@mul_le_mul_left (@pow2 x6) (@Nat.succ @Nat.zero) (@Nat.succ x7) (@succ_le_succ @Nat.zero x7 (@le_zero x7)))) (@eq_subst.{((0) + 1)} @Nat (fun (x10 : @Nat) => (@DLe (@mul (@pow2 x6) x10) x6)) (@history_at.{0, 0} @Nat @Bool (fun (x10 : @Nat) => (fun (x11 : @Bool) => (x0 x10))) x6 (fun (x10 : @Nat) => @Bool.true) x6) (@Nat.succ x7) x9 (@pure_chain_pow2_le x0 x1 x6 x6))))))))) (@history_at.{0, 0} @Nat @Bool (fun (x7 : @Nat) => (fun (x8 : @Bool) => (x0 x7))) x6 (fun (x7 : @Nat) => @Bool.true) x6) (@Eq.refl.{((0) + 1)} @Nat (@history_at.{0, 0} @Nat @Bool (fun (x7 : @Nat) => (fun (x8 : @Bool) => (x0 x7))) x6 (fun (x7 : @Nat) => @Bool.true) x6))); (@And.intro (@Eq.{((0) + 1)} @Nat (@history_at.{0, 0} @Nat @Bool (fun (x8 : @Nat) => (fun (x9 : @Bool) => (x0 x8))) x6 (fun (x8 : @Nat) => @Bool.true) x6) @Nat.zero) (@Not (@Gfp.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x8 : @Nat) => (fun (x9 : @Nat) => (@Eq.{((0) + 1)} @Nat x9 (x0 x8)))) (fun (x8 : @Nat) => (@DLe (@Nat.succ @Nat.zero) x8))) x6)) x7 (fun (x8 : (@Gfp.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x8 : @Nat) => (fun (x9 : @Nat) => (@Eq.{((0) + 1)} @Nat x9 (x0 x8)))) (fun (x8 : @Nat) => (@DLe (@Nat.succ @Nat.zero) x8))) x6)) => (@Exists.rec.{((0) + 1)} (∀ (x9 : @Nat), (Sort 0)) (fun (x9 : (∀ (x9 : @Nat), (Sort 0))) => (@And (@PostFixed.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x10 : @Nat) => (fun (x11 : @Nat) => (@Eq.{((0) + 1)} @Nat x11 (x0 x10)))) (fun (x10 : @Nat) => (@DLe (@Nat.succ @Nat.zero) x10))) x9) (x9 x6))) (fun (x9 : (@Gfp.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x9 : @Nat) => (fun (x10 : @Nat) => (@Eq.{((0) + 1)} @Nat x10 (x0 x9)))) (fun (x9 : @Nat) => (@DLe (@Nat.succ @Nat.zero) x9))) x6)) => @False) (fun (x9 : (∀ (x9 : @Nat), (Sort 0))) => (fun (x10 : ((fun (x10 : (∀ (x10 : @Nat), (Sort 0))) => (@And (@PostFixed.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x11 : @Nat) => (fun (x12 : @Nat) => (@Eq.{((0) + 1)} @Nat x12 (x0 x11)))) (fun (x11 : @Nat) => (@DLe (@Nat.succ @Nat.zero) x11))) x10) (x10 x6))) x9)) => (let x11 : (@PostFixed.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x11 : @Nat) => (fun (x12 : @Nat) => (@Eq.{((0) + 1)} @Nat x12 (x0 x11)))) (fun (x11 : @Nat) => (@DLe (@Nat.succ @Nat.zero) x11))) x9) := (@and_left (@PostFixed.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x11 : @Nat) => (fun (x12 : @Nat) => (@Eq.{((0) + 1)} @Nat x12 (x0 x11)))) (fun (x11 : @Nat) => (@DLe (@Nat.succ @Nat.zero) x11))) x9) (x9 x6) x10); (let x12 : (x9 (@history_at.{0, 0} @Nat @Bool (fun (x12 : @Nat) => (fun (x13 : @Bool) => (x0 x12))) x6 (fun (x12 : @Nat) => @Bool.true) x6)) := (@Nat.rec.{0} (fun (x12 : @Nat) => (x9 (@history_at.{0, 0} @Nat @Bool (fun (x13 : @Nat) => (fun (x14 : @Bool) => (x0 x13))) x6 (fun (x13 : @Nat) => @Bool.true) x12))) (@and_right (@PostFixed.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x12 : @Nat) => (fun (x13 : @Nat) => (@Eq.{((0) + 1)} @Nat x13 (x0 x12)))) (fun (x12 : @Nat) => (@DLe (@Nat.succ @Nat.zero) x12))) x9) (x9 x6) x10) (fun (x12 : @Nat) => (fun (x13 : (x9 (@history_at.{0, 0} @Nat @Bool (fun (x13 : @Nat) => (fun (x14 : @Bool) => (x0 x13))) x6 (fun (x13 : @Nat) => @Bool.true) x12))) => (@and_right (@DLe (@Nat.succ @Nat.zero) (@history_at.{0, 0} @Nat @Bool (fun (x14 : @Nat) => (fun (x15 : @Bool) => (x0 x14))) x6 (fun (x14 : @Nat) => @Bool.true) x12)) (@Box.{0} @Nat (fun (x14 : @Nat) => (fun (x15 : @Nat) => (@Eq.{((0) + 1)} @Nat x15 (x0 x14)))) x9 (@history_at.{0, 0} @Nat @Bool (fun (x14 : @Nat) => (fun (x15 : @Bool) => (x0 x14))) x6 (fun (x14 : @Nat) => @Bool.true) x12)) (x11 (@history_at.{0, 0} @Nat @Bool (fun (x14 : @Nat) => (fun (x15 : @Bool) => (x0 x14))) x6 (fun (x14 : @Nat) => @Bool.true) x12) x13) (x0 (@history_at.{0, 0} @Nat @Bool (fun (x14 : @Nat) => (fun (x15 : @Bool) => (x0 x14))) x6 (fun (x14 : @Nat) => @Bool.true) x12)) (@Eq.refl.{((0) + 1)} @Nat (x0 (@history_at.{0, 0} @Nat @Bool (fun (x14 : @Nat) => (fun (x15 : @Bool) => (x0 x14))) x6 (fun (x14 : @Nat) => @Bool.true) x12)))))) x6); (@not_succ_le_zero @Nat.zero (@eq_subst.{((0) + 1)} @Nat (fun (x13 : @Nat) => (@DLe (@Nat.succ @Nat.zero) x13)) (@history_at.{0, 0} @Nat @Bool (fun (x13 : @Nat) => (fun (x14 : @Bool) => (x0 x13))) x6 (fun (x13 : @Nat) => @Bool.true) x6) @Nat.zero x7 (@and_left (@DLe (@Nat.succ @Nat.zero) (@history_at.{0, 0} @Nat @Bool (fun (x13 : @Nat) => (fun (x14 : @Bool) => (x0 x13))) x6 (fun (x13 : @Nat) => @Bool.true) x6)) (@Box.{0} @Nat (fun (x13 : @Nat) => (fun (x14 : @Nat) => (@Eq.{((0) + 1)} @Nat x14 (x0 x13)))) x9 (@history_at.{0, 0} @Nat @Bool (fun (x13 : @Nat) => (fun (x14 : @Bool) => (x0 x13))) x6 (fun (x13 : @Nat) => @Bool.true) x6)) (x11 (@history_at.{0, 0} @Nat @Bool (fun (x13 : @Nat) => (fun (x14 : @Bool) => (x0 x13))) x6 (fun (x13 : @Nat) => @Bool.true) x6) x12)))))))) x8))))) (@And.intro (@Closed.{0} @Nat x4 (fun (x6 : @Nat) => (@DLe x3 x6))) (∀ (x6 : @Nat), (∀ (x7 : (@DLe x3 x6)), (@Gfp.{0} @Nat (@guardBoxOp.{0} @Nat x4 (fun (x8 : @Nat) => (@DLe x3 x8))) x6))) x5 (fun (x6 : @Nat) => (fun (x7 : (@DLe x3 x6)) => (@closed_implies_gfp.{0} @Nat x4 (fun (x8 : @Nat) => (@DLe x3 x8)) (fun (x8 : @Nat) => (@DLe x3 x8)) (fun (x8 : @Nat) => (fun (x9 : (@DLe x3 x8)) => x9)) x5 x6 x7)))))))))))

theorem tier5_emergence_master : (@And (@And (@RightCancellative.{0} @Nat @nat_is_ordered_scale) (@Eq.{((0) + 1)} @Nat (@scale_unit_one.{0} @Nat @nat_is_ordered_scale) (@Nat.succ @Nat.zero))) (@And (@And (@H5Sub @HeytingFive.left) (@And (@H5Sub @HeytingFive.right) (@And (@Eq.{((0) + 1)} @HeytingFive (@h5_join @HeytingFive.left @HeytingFive.right) @HeytingFive.mid) (@Not (@H5Sub (@h5_join @HeytingFive.left @HeytingFive.right)))))) (@And (@And (@Eq.{((0) + 1)} (∀ (x0 : @Lv3), (∀ (x1 : @Lv3), (Sort 0))) (@scale_le.{0} @Lv3 @lv3_sat_scale) (@scale_le.{0} @Lv3 @lv3_max_scale)) (@And (@Eq.{((0) + 1)} @Lv3 (@scale_zero.{0} @Lv3 @lv3_sat_scale) (@scale_zero.{0} @Lv3 @lv3_max_scale)) (@And (@scale_le.{0} @Lv3 @lv3_max_scale (@scale_add.{0} @Lv3 @lv3_max_scale @Lv3.mid @Lv3.mid) @Lv3.mid) (@Not (@scale_le.{0} @Lv3 @lv3_sat_scale (@scale_add.{0} @Lv3 @lv3_sat_scale @Lv3.mid @Lv3.mid) @Lv3.mid))))) (@And (∀ (x0 : (∀ (x0 : @Nat), @Nat)), (∀ (x1 : (∀ (x1 : @Nat), (@DLe (@mul (@Nat.succ (@Nat.succ @Nat.zero)) (x0 x1)) x1))), (∀ (x2 : (∀ (x2 : @Nat), (∀ (x3 : @Nat), @Nat))), (∀ (x3 : @Nat), (@And (∀ (x4 : @Nat), (@And (@Eq.{((0) + 1)} @Nat (@history_at.{0, 0} @Nat @Bool (fun (x5 : @Nat) => (fun (x6 : @Bool) => (x0 x5))) x4 (fun (x5 : @Nat) => @Bool.true) x4) @Nat.zero) (@Not (@Gfp.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x5 : @Nat) => (fun (x6 : @Nat) => (@Eq.{((0) + 1)} @Nat x6 (x0 x5)))) (fun (x5 : @Nat) => (@DLe (@Nat.succ @Nat.zero) x5))) x4)))) (@And (@Closed.{0} @Nat (fun (x4 : @Nat) => (fun (x5 : @Nat) => (@Exists.{((0) + 1)} @Nat (fun (x6 : @Nat) => (@Eq.{((0) + 1)} @Nat x5 (@residual_step x2 x4 x6)))))) (fun (x4 : @Nat) => (@DLe x3 x4))) (∀ (x4 : @Nat), (∀ (x5 : (@DLe x3 x4)), (@Gfp.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x6 : @Nat) => (fun (x7 : @Nat) => (@Exists.{((0) + 1)} @Nat (fun (x8 : @Nat) => (@Eq.{((0) + 1)} @Nat x7 (@residual_step x2 x6 x8)))))) (fun (x6 : @Nat) => (@DLe x3 x6))) x4))))))))) @True)))) :=
  (@And.intro (@And (@RightCancellative.{0} @Nat @nat_is_ordered_scale) (@Eq.{((0) + 1)} @Nat (@scale_unit_one.{0} @Nat @nat_is_ordered_scale) (@Nat.succ @Nat.zero))) (@And (@And (@H5Sub @HeytingFive.left) (@And (@H5Sub @HeytingFive.right) (@And (@Eq.{((0) + 1)} @HeytingFive (@h5_join @HeytingFive.left @HeytingFive.right) @HeytingFive.mid) (@Not (@H5Sub (@h5_join @HeytingFive.left @HeytingFive.right)))))) (@And (@And (@Eq.{((0) + 1)} (∀ (x0 : @Lv3), (∀ (x1 : @Lv3), (Sort 0))) (@scale_le.{0} @Lv3 @lv3_sat_scale) (@scale_le.{0} @Lv3 @lv3_max_scale)) (@And (@Eq.{((0) + 1)} @Lv3 (@scale_zero.{0} @Lv3 @lv3_sat_scale) (@scale_zero.{0} @Lv3 @lv3_max_scale)) (@And (@scale_le.{0} @Lv3 @lv3_max_scale (@scale_add.{0} @Lv3 @lv3_max_scale @Lv3.mid @Lv3.mid) @Lv3.mid) (@Not (@scale_le.{0} @Lv3 @lv3_sat_scale (@scale_add.{0} @Lv3 @lv3_sat_scale @Lv3.mid @Lv3.mid) @Lv3.mid))))) (@And (∀ (x0 : (∀ (x0 : @Nat), @Nat)), (∀ (x1 : (∀ (x1 : @Nat), (@DLe (@mul (@Nat.succ (@Nat.succ @Nat.zero)) (x0 x1)) x1))), (∀ (x2 : (∀ (x2 : @Nat), (∀ (x3 : @Nat), @Nat))), (∀ (x3 : @Nat), (@And (∀ (x4 : @Nat), (@And (@Eq.{((0) + 1)} @Nat (@history_at.{0, 0} @Nat @Bool (fun (x5 : @Nat) => (fun (x6 : @Bool) => (x0 x5))) x4 (fun (x5 : @Nat) => @Bool.true) x4) @Nat.zero) (@Not (@Gfp.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x5 : @Nat) => (fun (x6 : @Nat) => (@Eq.{((0) + 1)} @Nat x6 (x0 x5)))) (fun (x5 : @Nat) => (@DLe (@Nat.succ @Nat.zero) x5))) x4)))) (@And (@Closed.{0} @Nat (fun (x4 : @Nat) => (fun (x5 : @Nat) => (@Exists.{((0) + 1)} @Nat (fun (x6 : @Nat) => (@Eq.{((0) + 1)} @Nat x5 (@residual_step x2 x4 x6)))))) (fun (x4 : @Nat) => (@DLe x3 x4))) (∀ (x4 : @Nat), (∀ (x5 : (@DLe x3 x4)), (@Gfp.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x6 : @Nat) => (fun (x7 : @Nat) => (@Exists.{((0) + 1)} @Nat (fun (x8 : @Nat) => (@Eq.{((0) + 1)} @Nat x7 (@residual_step x2 x6 x8)))))) (fun (x6 : @Nat) => (@DLe x3 x6))) x4))))))))) @True))) @nat_scale_satisfies_laws (@And.intro (@And (@H5Sub @HeytingFive.left) (@And (@H5Sub @HeytingFive.right) (@And (@Eq.{((0) + 1)} @HeytingFive (@h5_join @HeytingFive.left @HeytingFive.right) @HeytingFive.mid) (@Not (@H5Sub (@h5_join @HeytingFive.left @HeytingFive.right)))))) (@And (@And (@Eq.{((0) + 1)} (∀ (x0 : @Lv3), (∀ (x1 : @Lv3), (Sort 0))) (@scale_le.{0} @Lv3 @lv3_sat_scale) (@scale_le.{0} @Lv3 @lv3_max_scale)) (@And (@Eq.{((0) + 1)} @Lv3 (@scale_zero.{0} @Lv3 @lv3_sat_scale) (@scale_zero.{0} @Lv3 @lv3_max_scale)) (@And (@scale_le.{0} @Lv3 @lv3_max_scale (@scale_add.{0} @Lv3 @lv3_max_scale @Lv3.mid @Lv3.mid) @Lv3.mid) (@Not (@scale_le.{0} @Lv3 @lv3_sat_scale (@scale_add.{0} @Lv3 @lv3_sat_scale @Lv3.mid @Lv3.mid) @Lv3.mid))))) (@And (∀ (x0 : (∀ (x0 : @Nat), @Nat)), (∀ (x1 : (∀ (x1 : @Nat), (@DLe (@mul (@Nat.succ (@Nat.succ @Nat.zero)) (x0 x1)) x1))), (∀ (x2 : (∀ (x2 : @Nat), (∀ (x3 : @Nat), @Nat))), (∀ (x3 : @Nat), (@And (∀ (x4 : @Nat), (@And (@Eq.{((0) + 1)} @Nat (@history_at.{0, 0} @Nat @Bool (fun (x5 : @Nat) => (fun (x6 : @Bool) => (x0 x5))) x4 (fun (x5 : @Nat) => @Bool.true) x4) @Nat.zero) (@Not (@Gfp.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x5 : @Nat) => (fun (x6 : @Nat) => (@Eq.{((0) + 1)} @Nat x6 (x0 x5)))) (fun (x5 : @Nat) => (@DLe (@Nat.succ @Nat.zero) x5))) x4)))) (@And (@Closed.{0} @Nat (fun (x4 : @Nat) => (fun (x5 : @Nat) => (@Exists.{((0) + 1)} @Nat (fun (x6 : @Nat) => (@Eq.{((0) + 1)} @Nat x5 (@residual_step x2 x4 x6)))))) (fun (x4 : @Nat) => (@DLe x3 x4))) (∀ (x4 : @Nat), (∀ (x5 : (@DLe x3 x4)), (@Gfp.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x6 : @Nat) => (fun (x7 : @Nat) => (@Exists.{((0) + 1)} @Nat (fun (x8 : @Nat) => (@Eq.{((0) + 1)} @Nat x7 (@residual_step x2 x6 x8)))))) (fun (x6 : @Nat) => (@DLe x3 x6))) x4))))))))) @True)) @h5_join_escapes (@And.intro (@And (@Eq.{((0) + 1)} (∀ (x0 : @Lv3), (∀ (x1 : @Lv3), (Sort 0))) (@scale_le.{0} @Lv3 @lv3_sat_scale) (@scale_le.{0} @Lv3 @lv3_max_scale)) (@And (@Eq.{((0) + 1)} @Lv3 (@scale_zero.{0} @Lv3 @lv3_sat_scale) (@scale_zero.{0} @Lv3 @lv3_max_scale)) (@And (@scale_le.{0} @Lv3 @lv3_max_scale (@scale_add.{0} @Lv3 @lv3_max_scale @Lv3.mid @Lv3.mid) @Lv3.mid) (@Not (@scale_le.{0} @Lv3 @lv3_sat_scale (@scale_add.{0} @Lv3 @lv3_sat_scale @Lv3.mid @Lv3.mid) @Lv3.mid))))) (@And (∀ (x0 : (∀ (x0 : @Nat), @Nat)), (∀ (x1 : (∀ (x1 : @Nat), (@DLe (@mul (@Nat.succ (@Nat.succ @Nat.zero)) (x0 x1)) x1))), (∀ (x2 : (∀ (x2 : @Nat), (∀ (x3 : @Nat), @Nat))), (∀ (x3 : @Nat), (@And (∀ (x4 : @Nat), (@And (@Eq.{((0) + 1)} @Nat (@history_at.{0, 0} @Nat @Bool (fun (x5 : @Nat) => (fun (x6 : @Bool) => (x0 x5))) x4 (fun (x5 : @Nat) => @Bool.true) x4) @Nat.zero) (@Not (@Gfp.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x5 : @Nat) => (fun (x6 : @Nat) => (@Eq.{((0) + 1)} @Nat x6 (x0 x5)))) (fun (x5 : @Nat) => (@DLe (@Nat.succ @Nat.zero) x5))) x4)))) (@And (@Closed.{0} @Nat (fun (x4 : @Nat) => (fun (x5 : @Nat) => (@Exists.{((0) + 1)} @Nat (fun (x6 : @Nat) => (@Eq.{((0) + 1)} @Nat x5 (@residual_step x2 x4 x6)))))) (fun (x4 : @Nat) => (@DLe x3 x4))) (∀ (x4 : @Nat), (∀ (x5 : (@DLe x3 x4)), (@Gfp.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x6 : @Nat) => (fun (x7 : @Nat) => (@Exists.{((0) + 1)} @Nat (fun (x8 : @Nat) => (@Eq.{((0) + 1)} @Nat x7 (@residual_step x2 x6 x8)))))) (fun (x6 : @Nat) => (@DLe x3 x6))) x4))))))))) @True) @scale_add_not_determined_by_order (@And.intro (∀ (x0 : (∀ (x0 : @Nat), @Nat)), (∀ (x1 : (∀ (x1 : @Nat), (@DLe (@mul (@Nat.succ (@Nat.succ @Nat.zero)) (x0 x1)) x1))), (∀ (x2 : (∀ (x2 : @Nat), (∀ (x3 : @Nat), @Nat))), (∀ (x3 : @Nat), (@And (∀ (x4 : @Nat), (@And (@Eq.{((0) + 1)} @Nat (@history_at.{0, 0} @Nat @Bool (fun (x5 : @Nat) => (fun (x6 : @Bool) => (x0 x5))) x4 (fun (x5 : @Nat) => @Bool.true) x4) @Nat.zero) (@Not (@Gfp.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x5 : @Nat) => (fun (x6 : @Nat) => (@Eq.{((0) + 1)} @Nat x6 (x0 x5)))) (fun (x5 : @Nat) => (@DLe (@Nat.succ @Nat.zero) x5))) x4)))) (@And (@Closed.{0} @Nat (fun (x4 : @Nat) => (fun (x5 : @Nat) => (@Exists.{((0) + 1)} @Nat (fun (x6 : @Nat) => (@Eq.{((0) + 1)} @Nat x5 (@residual_step x2 x4 x6)))))) (fun (x4 : @Nat) => (@DLe x3 x4))) (∀ (x4 : @Nat), (∀ (x5 : (@DLe x3 x4)), (@Gfp.{0} @Nat (@guardBoxOp.{0} @Nat (fun (x6 : @Nat) => (fun (x7 : @Nat) => (@Exists.{((0) + 1)} @Nat (fun (x8 : @Nat) => (@Eq.{((0) + 1)} @Nat x7 (@residual_step x2 x6 x8)))))) (fun (x6 : @Nat) => (@DLe x3 x6))) x4))))))))) @True @pure_chain_drains_vs_residual_preserves @True.intro))))

end
end DaoliKernelV2Export

end WenCone.tier5_emergence_master

namespace WenCone.false_elim_prop
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def false_elim.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : @False), x0)) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : @False) => (@False.rec.{u0} (fun (x2 : @False) => x0) x1)))

theorem false_elim_prop : (∀ (x0 : (Sort 0)), (∀ (x1 : @False), x0)) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : @False) => (@false_elim.{0} x0 x1)))

end
end DaoliKernelV2Export

end WenCone.false_elim_prop

namespace WenCone.mul_zero_right
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

inductive Nat : (Sort ((0) + 1)) where
  | zero : @Nat
  | succ : (∀ (x0 : @Nat), @Nat)

def add : (∀ (x0 : @Nat), (∀ (x1 : @Nat), @Nat)) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (@Nat.rec.{((0) + 1)} (fun (x2 : @Nat) => @Nat) x1 (fun (x2 : @Nat) => (fun (x3 : @Nat) => (@Nat.succ x3))) x0)))

def mul : (∀ (x0 : @Nat), (∀ (x1 : @Nat), @Nat)) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (@Nat.rec.{((0) + 1)} (fun (x2 : @Nat) => @Nat) @Nat.zero (fun (x2 : @Nat) => (fun (x3 : @Nat) => (@add x1 x3))) x0)))

theorem mul_zero_right : (∀ (x0 : @Nat), (@Eq.{((0) + 1)} @Nat (@mul x0 @Nat.zero) @Nat.zero)) :=
  (fun (x0 : @Nat) => (@Nat.rec.{0} (fun (x1 : @Nat) => (@Eq.{((0) + 1)} @Nat (@mul x1 @Nat.zero) @Nat.zero)) (@Eq.refl.{((0) + 1)} @Nat @Nat.zero) (fun (x1 : @Nat) => (fun (x2 : (@Eq.{((0) + 1)} @Nat (@mul x1 @Nat.zero) @Nat.zero)) => x2)) x0))

end
end DaoliKernelV2Export

end WenCone.mul_zero_right

namespace WenCone.scale_le_refl
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

inductive OrderedScale.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (Sort ((u0) + 1))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (∀ (x2 : x0), (∀ (x3 : x0), x0))), (∀ (x3 : (∀ (x3 : x0), (∀ (x4 : x0), (Sort 0)))), (∀ (x4 : x0), (∀ (x5 : (∀ (x5 : x0), (x3 x5 x5))), (∀ (x6 : (∀ (x6 : x0), (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : (x3 x6 x7)), (∀ (x10 : (x3 x7 x8)), (x3 x6 x8))))))), (∀ (x7 : (∀ (x7 : x0), (@Eq.{((u0) + 1)} x0 (x2 x1 x7) x7))), (∀ (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x2 x8 x1) x8))), (∀ (x9 : (∀ (x9 : x0), (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : (x3 x9 x10)), (∀ (x14 : (x3 x11 x12)), (x3 (x2 x9 x11) (x2 x10 x12))))))))), (@OrderedScale x0)))))))))))

def scale_le.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{(imax ((u0) + 1) (max ((u0) + 1) ((0) + 1))), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => (∀ (x3 : x0), (∀ (x4 : x0), (Sort 0)))) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x4))))))))) x1)))

theorem scale_le_refl.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (@scale_le.{u0} x0 x1 x2 x2)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (fun (x2 : x0) => (@OrderedScale.rec.{0, u0} x0 (fun (x3 : (@OrderedScale.{u0} x0)) => (@scale_le.{u0} x0 x3 x2 x2)) (fun (x3 : x0) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), x0))) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x0), (Sort 0)))) => (fun (x6 : x0) => (fun (x7 : (∀ (x7 : x0), (x5 x7 x7))) => (fun (x8 : (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : x0), (∀ (x11 : (x5 x8 x9)), (∀ (x12 : (x5 x9 x10)), (x5 x8 x10))))))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x4 x3 x9) x9))) => (fun (x10 : (∀ (x10 : x0), (@Eq.{((u0) + 1)} x0 (x4 x10 x3) x10))) => (fun (x11 : (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : x0), (∀ (x15 : (x5 x11 x12)), (∀ (x16 : (x5 x13 x14)), (x5 (x4 x11 x13) (x4 x12 x14))))))))) => (x7 x2)))))))))) x1))))

end
end DaoliKernelV2Export

end WenCone.scale_le_refl

namespace WenCone.scale_le_trans
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

inductive OrderedScale.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (Sort ((u0) + 1))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (∀ (x2 : x0), (∀ (x3 : x0), x0))), (∀ (x3 : (∀ (x3 : x0), (∀ (x4 : x0), (Sort 0)))), (∀ (x4 : x0), (∀ (x5 : (∀ (x5 : x0), (x3 x5 x5))), (∀ (x6 : (∀ (x6 : x0), (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : (x3 x6 x7)), (∀ (x10 : (x3 x7 x8)), (x3 x6 x8))))))), (∀ (x7 : (∀ (x7 : x0), (@Eq.{((u0) + 1)} x0 (x2 x1 x7) x7))), (∀ (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x2 x8 x1) x8))), (∀ (x9 : (∀ (x9 : x0), (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : (x3 x9 x10)), (∀ (x14 : (x3 x11 x12)), (x3 (x2 x9 x11) (x2 x10 x12))))))))), (@OrderedScale x0)))))))))))

def scale_le.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{(imax ((u0) + 1) (max ((u0) + 1) ((0) + 1))), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => (∀ (x3 : x0), (∀ (x4 : x0), (Sort 0)))) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x4))))))))) x1)))

theorem scale_le_trans.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : (@scale_le.{u0} x0 x1 x2 x3)), (∀ (x6 : (@scale_le.{u0} x0 x1 x3 x4)), (@scale_le.{u0} x0 x1 x2 x4)))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : (@scale_le.{u0} x0 x1 x2 x3)) => (fun (x6 : (@scale_le.{u0} x0 x1 x3 x4)) => (@OrderedScale.rec.{0, u0} x0 (fun (x7 : (@OrderedScale.{u0} x0)) => (∀ (x8 : (@scale_le.{u0} x0 x7 x2 x3)), (∀ (x9 : (@scale_le.{u0} x0 x7 x3 x4)), (@scale_le.{u0} x0 x7 x2 x4)))) (fun (x7 : x0) => (fun (x8 : (∀ (x8 : x0), (∀ (x9 : x0), x0))) => (fun (x9 : (∀ (x9 : x0), (∀ (x10 : x0), (Sort 0)))) => (fun (x10 : x0) => (fun (x11 : (∀ (x11 : x0), (x9 x11 x11))) => (fun (x12 : (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : x0), (∀ (x15 : (x9 x12 x13)), (∀ (x16 : (x9 x13 x14)), (x9 x12 x14))))))) => (fun (x13 : (∀ (x13 : x0), (@Eq.{((u0) + 1)} x0 (x8 x7 x13) x13))) => (fun (x14 : (∀ (x14 : x0), (@Eq.{((u0) + 1)} x0 (x8 x14 x7) x14))) => (fun (x15 : (∀ (x15 : x0), (∀ (x16 : x0), (∀ (x17 : x0), (∀ (x18 : x0), (∀ (x19 : (x9 x15 x16)), (∀ (x20 : (x9 x17 x18)), (x9 (x8 x15 x17) (x8 x16 x18))))))))) => (x12 x2 x3 x4)))))))))) x1 x5 x6))))))))

end
end DaoliKernelV2Export

end WenCone.scale_le_trans

namespace WenCone.scale_add_le_add
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

inductive OrderedScale.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (Sort ((u0) + 1))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (∀ (x2 : x0), (∀ (x3 : x0), x0))), (∀ (x3 : (∀ (x3 : x0), (∀ (x4 : x0), (Sort 0)))), (∀ (x4 : x0), (∀ (x5 : (∀ (x5 : x0), (x3 x5 x5))), (∀ (x6 : (∀ (x6 : x0), (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : (x3 x6 x7)), (∀ (x10 : (x3 x7 x8)), (x3 x6 x8))))))), (∀ (x7 : (∀ (x7 : x0), (@Eq.{((u0) + 1)} x0 (x2 x1 x7) x7))), (∀ (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x2 x8 x1) x8))), (∀ (x9 : (∀ (x9 : x0), (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : (x3 x9 x10)), (∀ (x14 : (x3 x11 x12)), (x3 (x2 x9 x11) (x2 x10 x12))))))))), (@OrderedScale x0)))))))))))

def scale_add.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), x0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{((u0) + 1), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => (∀ (x3 : x0), (∀ (x4 : x0), x0))) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x3))))))))) x1)))

def scale_le.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{(imax ((u0) + 1) (max ((u0) + 1) ((0) + 1))), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => (∀ (x3 : x0), (∀ (x4 : x0), (Sort 0)))) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x4))))))))) x1)))

theorem scale_add_le_add.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : x0), (∀ (x6 : (@scale_le.{u0} x0 x1 x2 x3)), (∀ (x7 : (@scale_le.{u0} x0 x1 x4 x5)), (@scale_le.{u0} x0 x1 (@scale_add.{u0} x0 x1 x2 x4) (@scale_add.{u0} x0 x1 x3 x5)))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : x0) => (fun (x6 : (@scale_le.{u0} x0 x1 x2 x3)) => (fun (x7 : (@scale_le.{u0} x0 x1 x4 x5)) => (@OrderedScale.rec.{0, u0} x0 (fun (x8 : (@OrderedScale.{u0} x0)) => (∀ (x9 : (@scale_le.{u0} x0 x8 x2 x3)), (∀ (x10 : (@scale_le.{u0} x0 x8 x4 x5)), (@scale_le.{u0} x0 x8 (@scale_add.{u0} x0 x8 x2 x4) (@scale_add.{u0} x0 x8 x3 x5))))) (fun (x8 : x0) => (fun (x9 : (∀ (x9 : x0), (∀ (x10 : x0), x0))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (Sort 0)))) => (fun (x11 : x0) => (fun (x12 : (∀ (x12 : x0), (x10 x12 x12))) => (fun (x13 : (∀ (x13 : x0), (∀ (x14 : x0), (∀ (x15 : x0), (∀ (x16 : (x10 x13 x14)), (∀ (x17 : (x10 x14 x15)), (x10 x13 x15))))))) => (fun (x14 : (∀ (x14 : x0), (@Eq.{((u0) + 1)} x0 (x9 x8 x14) x14))) => (fun (x15 : (∀ (x15 : x0), (@Eq.{((u0) + 1)} x0 (x9 x15 x8) x15))) => (fun (x16 : (∀ (x16 : x0), (∀ (x17 : x0), (∀ (x18 : x0), (∀ (x19 : x0), (∀ (x20 : (x10 x16 x17)), (∀ (x21 : (x10 x18 x19)), (x10 (x9 x16 x18) (x9 x17 x19))))))))) => (x16 x2 x3 x4 x5)))))))))) x1 x6 x7)))))))))

end
end DaoliKernelV2Export

end WenCone.scale_add_le_add

namespace WenCone.gfp_unfold
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive And : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | intro : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (∀ (x3 : x1), (@And x0 x1)))))

theorem and_left : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x0))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x0) (fun (x3 : x0) => (fun (x4 : x1) => x3)) x2))))

theorem and_right : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x1))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x1) (fun (x3 : x0) => (fun (x4 : x1) => x4)) x2))))

inductive Exists.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (Sort 0))) where
  | intro : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : (x1 x2)), (@Exists x0 x1)))))

def MonotoneOp.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (Sort 0))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (∀ (x4 : (∀ (x4 : x0), (∀ (x5 : (x2 x4)), (x3 x4)))), (∀ (x5 : x0), (∀ (x6 : (x1 x2 x5)), (x1 x3 x5))))))))

def PostFixed.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (∀ (x3 : x0), (∀ (x4 : (x2 x3)), (x1 x2 x3))))))

def Gfp.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : x0), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : x0) => (@Exists.{((u0) + 1)} (∀ (x3 : x0), (Sort 0)) (fun (x3 : (∀ (x3 : x0), (Sort 0))) => (@And (@PostFixed.{u0} x0 x1 x3) (x3 x2)))))))

theorem gfp_coind.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : (@PostFixed.{u0} x0 x1 x2)), (∀ (x4 : x0), (∀ (x5 : (x2 x4)), (@Gfp.{u0} x0 x1 x4))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : (@PostFixed.{u0} x0 x1 x2)) => (fun (x4 : x0) => (fun (x5 : (x2 x4)) => (@Exists.intro.{((u0) + 1)} (∀ (x6 : x0), (Sort 0)) (fun (x6 : (∀ (x6 : x0), (Sort 0))) => (@And (@PostFixed.{u0} x0 x1 x6) (x6 x4))) x2 (@And.intro (@PostFixed.{u0} x0 x1 x2) (x2 x4) x3 x5))))))))

theorem gfp_unfold.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (@MonotoneOp.{u0} x0 x1)), (∀ (x3 : x0), (∀ (x4 : (@Gfp.{u0} x0 x1 x3)), (x1 (@Gfp.{u0} x0 x1) x3)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (@MonotoneOp.{u0} x0 x1)) => (fun (x3 : x0) => (fun (x4 : (@Gfp.{u0} x0 x1 x3)) => (@Exists.rec.{((u0) + 1)} (∀ (x5 : x0), (Sort 0)) (fun (x5 : (∀ (x5 : x0), (Sort 0))) => (@And (@PostFixed.{u0} x0 x1 x5) (x5 x3))) (fun (x5 : (@Gfp.{u0} x0 x1 x3)) => (x1 (@Gfp.{u0} x0 x1) x3)) (fun (x5 : (∀ (x5 : x0), (Sort 0))) => (fun (x6 : ((fun (x6 : (∀ (x6 : x0), (Sort 0))) => (@And (@PostFixed.{u0} x0 x1 x6) (x6 x3))) x5)) => (x2 x5 (@Gfp.{u0} x0 x1) (fun (x7 : x0) => (fun (x8 : (x5 x7)) => (@gfp_coind.{u0} x0 x1 x5 (@and_left (@PostFixed.{u0} x0 x1 x5) (x5 x3) x6) x7 x8))) x3 (@and_left (@PostFixed.{u0} x0 x1 x5) (x5 x3) x6 x3 (@and_right (@PostFixed.{u0} x0 x1 x5) (x5 x3) x6))))) x4))))))

end
end DaoliKernelV2Export

end WenCone.gfp_unfold

namespace WenCone.gfp_fold
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive And : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | intro : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (∀ (x3 : x1), (@And x0 x1)))))

theorem and_left : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x0))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x0) (fun (x3 : x0) => (fun (x4 : x1) => x3)) x2))))

theorem and_right : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x1))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x1) (fun (x3 : x0) => (fun (x4 : x1) => x4)) x2))))

inductive Exists.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (Sort 0))) where
  | intro : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : (x1 x2)), (@Exists x0 x1)))))

def MonotoneOp.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (Sort 0))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (∀ (x4 : (∀ (x4 : x0), (∀ (x5 : (x2 x4)), (x3 x4)))), (∀ (x5 : x0), (∀ (x6 : (x1 x2 x5)), (x1 x3 x5))))))))

def PostFixed.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (∀ (x3 : x0), (∀ (x4 : (x2 x3)), (x1 x2 x3))))))

def Gfp.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : x0), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : x0) => (@Exists.{((u0) + 1)} (∀ (x3 : x0), (Sort 0)) (fun (x3 : (∀ (x3 : x0), (Sort 0))) => (@And (@PostFixed.{u0} x0 x1 x3) (x3 x2)))))))

theorem gfp_coind.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : (@PostFixed.{u0} x0 x1 x2)), (∀ (x4 : x0), (∀ (x5 : (x2 x4)), (@Gfp.{u0} x0 x1 x4))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : (@PostFixed.{u0} x0 x1 x2)) => (fun (x4 : x0) => (fun (x5 : (x2 x4)) => (@Exists.intro.{((u0) + 1)} (∀ (x6 : x0), (Sort 0)) (fun (x6 : (∀ (x6 : x0), (Sort 0))) => (@And (@PostFixed.{u0} x0 x1 x6) (x6 x4))) x2 (@And.intro (@PostFixed.{u0} x0 x1 x2) (x2 x4) x3 x5))))))))

theorem gfp_unfold.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (@MonotoneOp.{u0} x0 x1)), (∀ (x3 : x0), (∀ (x4 : (@Gfp.{u0} x0 x1 x3)), (x1 (@Gfp.{u0} x0 x1) x3)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (@MonotoneOp.{u0} x0 x1)) => (fun (x3 : x0) => (fun (x4 : (@Gfp.{u0} x0 x1 x3)) => (@Exists.rec.{((u0) + 1)} (∀ (x5 : x0), (Sort 0)) (fun (x5 : (∀ (x5 : x0), (Sort 0))) => (@And (@PostFixed.{u0} x0 x1 x5) (x5 x3))) (fun (x5 : (@Gfp.{u0} x0 x1 x3)) => (x1 (@Gfp.{u0} x0 x1) x3)) (fun (x5 : (∀ (x5 : x0), (Sort 0))) => (fun (x6 : ((fun (x6 : (∀ (x6 : x0), (Sort 0))) => (@And (@PostFixed.{u0} x0 x1 x6) (x6 x3))) x5)) => (x2 x5 (@Gfp.{u0} x0 x1) (fun (x7 : x0) => (fun (x8 : (x5 x7)) => (@gfp_coind.{u0} x0 x1 x5 (@and_left (@PostFixed.{u0} x0 x1 x5) (x5 x3) x6) x7 x8))) x3 (@and_left (@PostFixed.{u0} x0 x1 x5) (x5 x3) x6 x3 (@and_right (@PostFixed.{u0} x0 x1 x5) (x5 x3) x6))))) x4))))))

theorem gfp_fold.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (@MonotoneOp.{u0} x0 x1)), (∀ (x3 : x0), (∀ (x4 : (x1 (@Gfp.{u0} x0 x1) x3)), (@Gfp.{u0} x0 x1 x3)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (@MonotoneOp.{u0} x0 x1)) => (fun (x3 : x0) => (fun (x4 : (x1 (@Gfp.{u0} x0 x1) x3)) => (@gfp_coind.{u0} x0 x1 (x1 (@Gfp.{u0} x0 x1)) (fun (x5 : x0) => (fun (x6 : (x1 (@Gfp.{u0} x0 x1) x5)) => (x2 (@Gfp.{u0} x0 x1) (x1 (@Gfp.{u0} x0 x1)) (fun (x7 : x0) => (fun (x8 : (@Gfp.{u0} x0 x1 x7)) => (@gfp_unfold.{u0} x0 x1 x2 x7 x8))) x5 x6))) x3 x4))))))

end
end DaoliKernelV2Export

end WenCone.gfp_fold

namespace WenCone.lfp_ind
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

def PreFixed.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (∀ (x3 : x0), (∀ (x4 : (x1 x2 x3)), (x2 x3))))))

def Lfp.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : x0), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : x0) => (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (∀ (x4 : (@PreFixed.{u0} x0 x1 x3)), (x3 x2))))))

theorem lfp_ind.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : (@PreFixed.{u0} x0 x1 x2)), (∀ (x4 : x0), (∀ (x5 : (@Lfp.{u0} x0 x1 x4)), (x2 x4))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : (@PreFixed.{u0} x0 x1 x2)) => (fun (x4 : x0) => (fun (x5 : (@Lfp.{u0} x0 x1 x4)) => (x5 x2 x3)))))))

end
end DaoliKernelV2Export

end WenCone.lfp_ind

namespace WenCone.lfp_fold
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

def MonotoneOp.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (Sort 0))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (∀ (x4 : (∀ (x4 : x0), (∀ (x5 : (x2 x4)), (x3 x4)))), (∀ (x5 : x0), (∀ (x6 : (x1 x2 x5)), (x1 x3 x5))))))))

def PreFixed.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (∀ (x3 : x0), (∀ (x4 : (x1 x2 x3)), (x2 x3))))))

def Lfp.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : x0), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : x0) => (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (∀ (x4 : (@PreFixed.{u0} x0 x1 x3)), (x3 x2))))))

theorem lfp_fold.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (@MonotoneOp.{u0} x0 x1)), (∀ (x3 : x0), (∀ (x4 : (x1 (@Lfp.{u0} x0 x1) x3)), (@Lfp.{u0} x0 x1 x3)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (@MonotoneOp.{u0} x0 x1)) => (fun (x3 : x0) => (fun (x4 : (x1 (@Lfp.{u0} x0 x1) x3)) => (fun (x5 : (∀ (x5 : x0), (Sort 0))) => (fun (x6 : (@PreFixed.{u0} x0 x1 x5)) => (x6 x3 (x2 (@Lfp.{u0} x0 x1) x5 (fun (x7 : x0) => (fun (x8 : (@Lfp.{u0} x0 x1 x7)) => (x8 x5 x6))) x3 x4)))))))))

end
end DaoliKernelV2Export

end WenCone.lfp_fold

namespace WenCone.lfp_unfold
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

def MonotoneOp.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (Sort 0))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (∀ (x4 : (∀ (x4 : x0), (∀ (x5 : (x2 x4)), (x3 x4)))), (∀ (x5 : x0), (∀ (x6 : (x1 x2 x5)), (x1 x3 x5))))))))

def PreFixed.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (∀ (x3 : x0), (∀ (x4 : (x1 x2 x3)), (x2 x3))))))

def Lfp.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : x0), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : x0) => (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (∀ (x4 : (@PreFixed.{u0} x0 x1 x3)), (x3 x2))))))

theorem lfp_ind.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : (@PreFixed.{u0} x0 x1 x2)), (∀ (x4 : x0), (∀ (x5 : (@Lfp.{u0} x0 x1 x4)), (x2 x4))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : (@PreFixed.{u0} x0 x1 x2)) => (fun (x4 : x0) => (fun (x5 : (@Lfp.{u0} x0 x1 x4)) => (x5 x2 x3)))))))

theorem lfp_fold.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (@MonotoneOp.{u0} x0 x1)), (∀ (x3 : x0), (∀ (x4 : (x1 (@Lfp.{u0} x0 x1) x3)), (@Lfp.{u0} x0 x1 x3)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (@MonotoneOp.{u0} x0 x1)) => (fun (x3 : x0) => (fun (x4 : (x1 (@Lfp.{u0} x0 x1) x3)) => (fun (x5 : (∀ (x5 : x0), (Sort 0))) => (fun (x6 : (@PreFixed.{u0} x0 x1 x5)) => (x6 x3 (x2 (@Lfp.{u0} x0 x1) x5 (fun (x7 : x0) => (fun (x8 : (@Lfp.{u0} x0 x1 x7)) => (x8 x5 x6))) x3 x4)))))))))

theorem lfp_unfold.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (@MonotoneOp.{u0} x0 x1)), (∀ (x3 : x0), (∀ (x4 : (@Lfp.{u0} x0 x1 x3)), (x1 (@Lfp.{u0} x0 x1) x3)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (@MonotoneOp.{u0} x0 x1)) => (fun (x3 : x0) => (fun (x4 : (@Lfp.{u0} x0 x1 x3)) => (@lfp_ind.{u0} x0 x1 (x1 (@Lfp.{u0} x0 x1)) (fun (x5 : x0) => (fun (x6 : (x1 (x1 (@Lfp.{u0} x0 x1)) x5)) => (x2 (x1 (@Lfp.{u0} x0 x1)) (@Lfp.{u0} x0 x1) (fun (x7 : x0) => (fun (x8 : (x1 (@Lfp.{u0} x0 x1) x7)) => (@lfp_fold.{u0} x0 x1 x2 x7 x8))) x5 x6))) x3 x4))))))

end
end DaoliKernelV2Export

end WenCone.lfp_unfold

namespace WenCone.agree_refutes_closed_cert
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def Not : (∀ (x0 : (Sort 0)), (Sort 0)) :=
  (fun (x0 : (Sort 0)) => (∀ (x1 : x0), @False))

inductive And : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | intro : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (∀ (x3 : x1), (@And x0 x1)))))

theorem and_left : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x0))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x0) (fun (x3 : x0) => (fun (x4 : x1) => x3)) x2))))

theorem and_right : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x1))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x1) (fun (x3 : x0) => (fun (x4 : x1) => x4)) x2))))

def Box.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : x0), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : x0) => (∀ (x4 : x0), (∀ (x5 : (x1 x3 x4)), (x2 x4)))))))

def Closed.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (∀ (x3 : x0), (∀ (x4 : (x2 x3)), (@Box.{u0} x0 x1 x2 x3))))))

theorem agree_refutes_closed_cert.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : (x1 x3 x4)), (∀ (x6 : (x2 x3)), (∀ (x7 : (@Not (x2 x4))), (∀ (x8 : (∀ (x8 : x0), (Sort 0))), (∀ (x9 : (@Closed.{u0} x0 x1 x8)), (@And (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10)))), (@Not (x8 x3))) (@And (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10)))), (x8 x4)) (@Not (@And (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10))) (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10))))))))))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : (x1 x3 x4)) => (fun (x6 : (x2 x3)) => (fun (x7 : (@Not (x2 x4))) => (fun (x8 : (∀ (x8 : x0), (Sort 0))) => (fun (x9 : (@Closed.{u0} x0 x1 x8)) => (@And.intro (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10)))), (@Not (x8 x3))) (@And (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10)))), (x8 x4)) (@Not (@And (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10))) (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10)))))) (fun (x10 : (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10)))) => (fun (x11 : (x8 x3)) => (x7 (x10 x4 (x9 x3 x11 x4 x5))))) (@And.intro (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10)))), (x8 x4)) (@Not (@And (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10))) (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10))))) (fun (x10 : (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10)))) => (x9 x3 (x10 x3 x6) x4 x5)) (fun (x10 : (@And (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10))) (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10))))) => (x7 (@and_right (∀ (x11 : x0), (∀ (x12 : (x2 x11)), (x8 x11))) (∀ (x11 : x0), (∀ (x12 : (x8 x11)), (x2 x11))) x10 x4 (x9 x3 (@and_left (∀ (x11 : x0), (∀ (x12 : (x2 x11)), (x8 x11))) (∀ (x11 : x0), (∀ (x12 : (x8 x11)), (x2 x11))) x10 x3 x6) x4 x5))))))))))))))))

end
end DaoliKernelV2Export

end WenCone.agree_refutes_closed_cert

namespace WenCone.widening_refines_separates
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def Not : (∀ (x0 : (Sort 0)), (Sort 0)) :=
  (fun (x0 : (Sort 0)) => (∀ (x1 : x0), @False))

inductive And : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | intro : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (∀ (x3 : x1), (@And x0 x1)))))

theorem and_left : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x0))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x0) (fun (x3 : x0) => (fun (x4 : x1) => x3)) x2))))

theorem and_right : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x1))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x1) (fun (x3 : x0) => (fun (x4 : x1) => x4)) x2))))

inductive Exists.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (Sort 0))) where
  | intro : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : (x1 x2)), (@Exists x0 x1)))))

def Box.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : x0), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : x0) => (∀ (x4 : x0), (∀ (x5 : (x1 x3 x4)), (x2 x4)))))))

def Closed.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (∀ (x3 : x0), (∀ (x4 : (x2 x3)), (@Box.{u0} x0 x1 x2 x3))))))

theorem agree_refutes_closed_cert.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : (x1 x3 x4)), (∀ (x6 : (x2 x3)), (∀ (x7 : (@Not (x2 x4))), (∀ (x8 : (∀ (x8 : x0), (Sort 0))), (∀ (x9 : (@Closed.{u0} x0 x1 x8)), (@And (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10)))), (@Not (x8 x3))) (@And (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10)))), (x8 x4)) (@Not (@And (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10))) (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10))))))))))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : (x1 x3 x4)) => (fun (x6 : (x2 x3)) => (fun (x7 : (@Not (x2 x4))) => (fun (x8 : (∀ (x8 : x0), (Sort 0))) => (fun (x9 : (@Closed.{u0} x0 x1 x8)) => (@And.intro (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10)))), (@Not (x8 x3))) (@And (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10)))), (x8 x4)) (@Not (@And (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10))) (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10)))))) (fun (x10 : (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10)))) => (fun (x11 : (x8 x3)) => (x7 (x10 x4 (x9 x3 x11 x4 x5))))) (@And.intro (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10)))), (x8 x4)) (@Not (@And (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10))) (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10))))) (fun (x10 : (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10)))) => (x9 x3 (x10 x3 x6) x4 x5)) (fun (x10 : (@And (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10))) (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10))))) => (x7 (@and_right (∀ (x11 : x0), (∀ (x12 : (x2 x11)), (x8 x11))) (∀ (x11 : x0), (∀ (x12 : (x8 x11)), (x2 x11))) x10 x4 (x9 x3 (@and_left (∀ (x11 : x0), (∀ (x12 : (x2 x11)), (x8 x11))) (∀ (x11 : x0), (∀ (x12 : (x8 x11)), (x2 x11))) x10 x3 x6) x4 x5))))))))))))))))

theorem widening_refines_separates.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (∀ (x3 : x0), (Sort 0)))), (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (∀ (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (∀ (x6 : (x2 x4 x5)), (x1 x4 x5))))), (∀ (x5 : x0), (∀ (x6 : x0), (∀ (x7 : (x1 x5 x6)), (∀ (x8 : (x3 x5)), (∀ (x9 : (@Not (x3 x6))), (∀ (x10 : (@Exists.{((u0) + 1)} (∀ (x10 : x0), (Sort 0)) (fun (x10 : (∀ (x10 : x0), (Sort 0))) => (@And (@Closed.{u0} x0 x2 x10) (∀ (x11 : x0), (@And (∀ (x12 : (x10 x11)), (x3 x11)) (∀ (x12 : (x3 x11)), (x10 x11)))))))), (@And (∀ (x11 : (∀ (x11 : x0), (Sort 0))), (∀ (x12 : (@Closed.{u0} x0 x1 x11)), (@Closed.{u0} x0 x2 x11))) (@And (@Not (@Exists.{((u0) + 1)} (∀ (x11 : x0), (Sort 0)) (fun (x11 : (∀ (x11 : x0), (Sort 0))) => (@And (@Closed.{u0} x0 x1 x11) (∀ (x12 : x0), (@And (∀ (x13 : (x11 x12)), (x3 x12)) (∀ (x13 : (x3 x12)), (x11 x12)))))))) (@And (@Not (x2 x5 x6)) (@Exists.{((u0) + 1)} x0 (fun (x11 : x0) => (@Exists.{((u0) + 1)} x0 (fun (x12 : x0) => (@And (x1 x11 x12) (@Not (x2 x11 x12))))))))))))))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (∀ (x3 : x0), (Sort 0)))) => (fun (x3 : (∀ (x3 : x0), (Sort 0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (∀ (x6 : (x2 x4 x5)), (x1 x4 x5))))) => (fun (x5 : x0) => (fun (x6 : x0) => (fun (x7 : (x1 x5 x6)) => (fun (x8 : (x3 x5)) => (fun (x9 : (@Not (x3 x6))) => (fun (x10 : (@Exists.{((u0) + 1)} (∀ (x10 : x0), (Sort 0)) (fun (x10 : (∀ (x10 : x0), (Sort 0))) => (@And (@Closed.{u0} x0 x2 x10) (∀ (x11 : x0), (@And (∀ (x12 : (x10 x11)), (x3 x11)) (∀ (x12 : (x3 x11)), (x10 x11)))))))) => (@Exists.rec.{((u0) + 1)} (∀ (x11 : x0), (Sort 0)) (fun (x11 : (∀ (x11 : x0), (Sort 0))) => (@And (@Closed.{u0} x0 x2 x11) (∀ (x12 : x0), (@And (∀ (x13 : (x11 x12)), (x3 x12)) (∀ (x13 : (x3 x12)), (x11 x12)))))) (fun (x11 : (@Exists.{((u0) + 1)} (∀ (x11 : x0), (Sort 0)) (fun (x11 : (∀ (x11 : x0), (Sort 0))) => (@And (@Closed.{u0} x0 x2 x11) (∀ (x12 : x0), (@And (∀ (x13 : (x11 x12)), (x3 x12)) (∀ (x13 : (x3 x12)), (x11 x12)))))))) => (@And (∀ (x12 : (∀ (x12 : x0), (Sort 0))), (∀ (x13 : (@Closed.{u0} x0 x1 x12)), (@Closed.{u0} x0 x2 x12))) (@And (@Not (@Exists.{((u0) + 1)} (∀ (x12 : x0), (Sort 0)) (fun (x12 : (∀ (x12 : x0), (Sort 0))) => (@And (@Closed.{u0} x0 x1 x12) (∀ (x13 : x0), (@And (∀ (x14 : (x12 x13)), (x3 x13)) (∀ (x14 : (x3 x13)), (x12 x13)))))))) (@And (@Not (x2 x5 x6)) (@Exists.{((u0) + 1)} x0 (fun (x12 : x0) => (@Exists.{((u0) + 1)} x0 (fun (x13 : x0) => (@And (x1 x12 x13) (@Not (x2 x12 x13))))))))))) (fun (x11 : (∀ (x11 : x0), (Sort 0))) => (fun (x12 : ((fun (x12 : (∀ (x12 : x0), (Sort 0))) => (@And (@Closed.{u0} x0 x2 x12) (∀ (x13 : x0), (@And (∀ (x14 : (x12 x13)), (x3 x13)) (∀ (x14 : (x3 x13)), (x12 x13)))))) x11)) => (let x13 : (@Not (x2 x5 x6)) := (fun (x13 : (x2 x5 x6)) => (x9 (@and_left (∀ (x14 : (x11 x6)), (x3 x6)) (∀ (x14 : (x3 x6)), (x11 x6)) (@and_right (@Closed.{u0} x0 x2 x11) (∀ (x14 : x0), (@And (∀ (x15 : (x11 x14)), (x3 x14)) (∀ (x15 : (x3 x14)), (x11 x14)))) x12 x6) (@and_left (@Closed.{u0} x0 x2 x11) (∀ (x14 : x0), (@And (∀ (x15 : (x11 x14)), (x3 x14)) (∀ (x15 : (x3 x14)), (x11 x14)))) x12 x5 (@and_right (∀ (x14 : (x11 x5)), (x3 x5)) (∀ (x14 : (x3 x5)), (x11 x5)) (@and_right (@Closed.{u0} x0 x2 x11) (∀ (x14 : x0), (@And (∀ (x15 : (x11 x14)), (x3 x14)) (∀ (x15 : (x3 x14)), (x11 x14)))) x12 x5) x8) x6 x13)))); (@And.intro (∀ (x14 : (∀ (x14 : x0), (Sort 0))), (∀ (x15 : (@Closed.{u0} x0 x1 x14)), (@Closed.{u0} x0 x2 x14))) (@And (@Not (@Exists.{((u0) + 1)} (∀ (x14 : x0), (Sort 0)) (fun (x14 : (∀ (x14 : x0), (Sort 0))) => (@And (@Closed.{u0} x0 x1 x14) (∀ (x15 : x0), (@And (∀ (x16 : (x14 x15)), (x3 x15)) (∀ (x16 : (x3 x15)), (x14 x15)))))))) (@And (@Not (x2 x5 x6)) (@Exists.{((u0) + 1)} x0 (fun (x14 : x0) => (@Exists.{((u0) + 1)} x0 (fun (x15 : x0) => (@And (x1 x14 x15) (@Not (x2 x14 x15))))))))) (fun (x14 : (∀ (x14 : x0), (Sort 0))) => (fun (x15 : (@Closed.{u0} x0 x1 x14)) => (fun (x16 : x0) => (fun (x17 : (x14 x16)) => (fun (x18 : x0) => (fun (x19 : (x2 x16 x18)) => (x15 x16 x17 x18 (x4 x16 x18 x19)))))))) (@And.intro (@Not (@Exists.{((u0) + 1)} (∀ (x14 : x0), (Sort 0)) (fun (x14 : (∀ (x14 : x0), (Sort 0))) => (@And (@Closed.{u0} x0 x1 x14) (∀ (x15 : x0), (@And (∀ (x16 : (x14 x15)), (x3 x15)) (∀ (x16 : (x3 x15)), (x14 x15)))))))) (@And (@Not (x2 x5 x6)) (@Exists.{((u0) + 1)} x0 (fun (x14 : x0) => (@Exists.{((u0) + 1)} x0 (fun (x15 : x0) => (@And (x1 x14 x15) (@Not (x2 x14 x15)))))))) (fun (x14 : (@Exists.{((u0) + 1)} (∀ (x14 : x0), (Sort 0)) (fun (x14 : (∀ (x14 : x0), (Sort 0))) => (@And (@Closed.{u0} x0 x1 x14) (∀ (x15 : x0), (@And (∀ (x16 : (x14 x15)), (x3 x15)) (∀ (x16 : (x3 x15)), (x14 x15)))))))) => (@Exists.rec.{((u0) + 1)} (∀ (x15 : x0), (Sort 0)) (fun (x15 : (∀ (x15 : x0), (Sort 0))) => (@And (@Closed.{u0} x0 x1 x15) (∀ (x16 : x0), (@And (∀ (x17 : (x15 x16)), (x3 x16)) (∀ (x17 : (x3 x16)), (x15 x16)))))) (fun (x15 : (@Exists.{((u0) + 1)} (∀ (x15 : x0), (Sort 0)) (fun (x15 : (∀ (x15 : x0), (Sort 0))) => (@And (@Closed.{u0} x0 x1 x15) (∀ (x16 : x0), (@And (∀ (x17 : (x15 x16)), (x3 x16)) (∀ (x17 : (x3 x16)), (x15 x16)))))))) => @False) (fun (x15 : (∀ (x15 : x0), (Sort 0))) => (fun (x16 : ((fun (x16 : (∀ (x16 : x0), (Sort 0))) => (@And (@Closed.{u0} x0 x1 x16) (∀ (x17 : x0), (@And (∀ (x18 : (x16 x17)), (x3 x17)) (∀ (x18 : (x3 x17)), (x16 x17)))))) x15)) => (@and_right (∀ (x17 : (∀ (x17 : x0), (∀ (x18 : (x3 x17)), (x15 x17)))), (x15 x6)) (@Not (@And (∀ (x17 : x0), (∀ (x18 : (x3 x17)), (x15 x17))) (∀ (x17 : x0), (∀ (x18 : (x15 x17)), (x3 x17))))) (@and_right (∀ (x17 : (∀ (x17 : x0), (∀ (x18 : (x15 x17)), (x3 x17)))), (@Not (x15 x5))) (@And (∀ (x17 : (∀ (x17 : x0), (∀ (x18 : (x3 x17)), (x15 x17)))), (x15 x6)) (@Not (@And (∀ (x17 : x0), (∀ (x18 : (x3 x17)), (x15 x17))) (∀ (x17 : x0), (∀ (x18 : (x15 x17)), (x3 x17)))))) (@agree_refutes_closed_cert.{u0} x0 x1 x3 x5 x6 x7 x8 x9 x15 (@and_left (@Closed.{u0} x0 x1 x15) (∀ (x17 : x0), (@And (∀ (x18 : (x15 x17)), (x3 x17)) (∀ (x18 : (x3 x17)), (x15 x17)))) x16))) (@And.intro (∀ (x17 : x0), (∀ (x18 : (x3 x17)), (x15 x17))) (∀ (x17 : x0), (∀ (x18 : (x15 x17)), (x3 x17))) (fun (x17 : x0) => (@and_right (∀ (x18 : (x15 x17)), (x3 x17)) (∀ (x18 : (x3 x17)), (x15 x17)) (@and_right (@Closed.{u0} x0 x1 x15) (∀ (x18 : x0), (@And (∀ (x19 : (x15 x18)), (x3 x18)) (∀ (x19 : (x3 x18)), (x15 x18)))) x16 x17))) (fun (x17 : x0) => (@and_left (∀ (x18 : (x15 x17)), (x3 x17)) (∀ (x18 : (x3 x17)), (x15 x17)) (@and_right (@Closed.{u0} x0 x1 x15) (∀ (x18 : x0), (@And (∀ (x19 : (x15 x18)), (x3 x18)) (∀ (x19 : (x3 x18)), (x15 x18)))) x16 x17))))))) x14)) (@And.intro (@Not (x2 x5 x6)) (@Exists.{((u0) + 1)} x0 (fun (x14 : x0) => (@Exists.{((u0) + 1)} x0 (fun (x15 : x0) => (@And (x1 x14 x15) (@Not (x2 x14 x15))))))) x13 (@Exists.intro.{((u0) + 1)} x0 (fun (x14 : x0) => (@Exists.{((u0) + 1)} x0 (fun (x15 : x0) => (@And (x1 x14 x15) (@Not (x2 x14 x15)))))) x5 (@Exists.intro.{((u0) + 1)} x0 (fun (x14 : x0) => (@And (x1 x5 x14) (@Not (x2 x5 x14)))) x6 (@And.intro (x1 x5 x6) (@Not (x2 x5 x6)) x7 x13))))))))) x10))))))))))))

end
end DaoliKernelV2Export

end WenCone.widening_refines_separates

namespace WenCone.h5_not_mid_of_sub
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def Not : (∀ (x0 : (Sort 0)), (Sort 0)) :=
  (fun (x0 : (Sort 0)) => (∀ (x1 : x0), @False))

inductive True : (Sort 0) where
  | intro : @True

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

inductive HeytingFive : (Sort ((0) + 1)) where
  | bot : @HeytingFive
  | left : @HeytingFive
  | right : @HeytingFive
  | mid : @HeytingFive
  | top : @HeytingFive

def h5_not_mid_prop : (∀ (x0 : @HeytingFive), (Sort 0)) :=
  (fun (x0 : @HeytingFive) => (@HeytingFive.rec.{((0) + 1)} (fun (x1 : @HeytingFive) => (Sort 0)) @True @True @True @False @True x0))

def H5Sub : (∀ (x0 : @HeytingFive), (Sort 0)) :=
  (fun (x0 : @HeytingFive) => (@Not (@Eq.{((0) + 1)} @HeytingFive x0 @HeytingFive.mid)))

theorem h5_not_mid_of_sub : (∀ (x0 : @HeytingFive), (∀ (x1 : (@H5Sub x0)), (@h5_not_mid_prop x0))) :=
  (fun (x0 : @HeytingFive) => (fun (x1 : (@H5Sub x0)) => (@HeytingFive.rec.{0} (fun (x2 : @HeytingFive) => (∀ (x3 : (@H5Sub x2)), (@h5_not_mid_prop x2))) (fun (x2 : (@H5Sub @HeytingFive.bot)) => @True.intro) (fun (x2 : (@H5Sub @HeytingFive.left)) => @True.intro) (fun (x2 : (@H5Sub @HeytingFive.right)) => @True.intro) (fun (x2 : (@H5Sub @HeytingFive.mid)) => (x2 (@Eq.refl.{((0) + 1)} @HeytingFive @HeytingFive.mid))) (fun (x2 : (@H5Sub @HeytingFive.top)) => @True.intro) x0 x1)))

end
end DaoliKernelV2Export

end WenCone.h5_not_mid_of_sub

namespace WenCone.h5_sub_closed_meet
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def Not : (∀ (x0 : (Sort 0)), (Sort 0)) :=
  (fun (x0 : (Sort 0)) => (∀ (x1 : x0), @False))

def false_elim.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : @False), x0)) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : @False) => (@False.rec.{u0} (fun (x2 : @False) => x0) x1)))

inductive True : (Sort 0) where
  | intro : @True

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

theorem eq_subst.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x2 x3)), (∀ (x5 : (x1 x2)), (x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (∀ (x1 : x0), (Sort 0))) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x2 x3)) => (fun (x5 : (x1 x2)) => (@Eq.rec.{0, u0} x0 x2 (fun (x6 : x0) => (fun (x7 : (@Eq.{u0} x0 x2 x6)) => (x1 x6))) x5 x3 x4)))))))

inductive HeytingFive : (Sort ((0) + 1)) where
  | bot : @HeytingFive
  | left : @HeytingFive
  | right : @HeytingFive
  | mid : @HeytingFive
  | top : @HeytingFive

def h5_meet : (∀ (x0 : @HeytingFive), (∀ (x1 : @HeytingFive), @HeytingFive)) :=
  (fun (x0 : @HeytingFive) => (fun (x1 : @HeytingFive) => (@HeytingFive.rec.{((0) + 1)} (fun (x2 : @HeytingFive) => @HeytingFive) @HeytingFive.bot (@HeytingFive.rec.{((0) + 1)} (fun (x2 : @HeytingFive) => @HeytingFive) @HeytingFive.bot @HeytingFive.left @HeytingFive.bot @HeytingFive.left @HeytingFive.left x1) (@HeytingFive.rec.{((0) + 1)} (fun (x2 : @HeytingFive) => @HeytingFive) @HeytingFive.bot @HeytingFive.bot @HeytingFive.right @HeytingFive.right @HeytingFive.right x1) x1 x1 x0)))

def h5_not_mid_prop : (∀ (x0 : @HeytingFive), (Sort 0)) :=
  (fun (x0 : @HeytingFive) => (@HeytingFive.rec.{((0) + 1)} (fun (x1 : @HeytingFive) => (Sort 0)) @True @True @True @False @True x0))

def H5Sub : (∀ (x0 : @HeytingFive), (Sort 0)) :=
  (fun (x0 : @HeytingFive) => (@Not (@Eq.{((0) + 1)} @HeytingFive x0 @HeytingFive.mid)))

theorem h5_sub_of_not_mid : (∀ (x0 : @HeytingFive), (∀ (x1 : (@h5_not_mid_prop x0)), (@H5Sub x0))) :=
  (fun (x0 : @HeytingFive) => (fun (x1 : (@h5_not_mid_prop x0)) => (fun (x2 : (@Eq.{((0) + 1)} @HeytingFive x0 @HeytingFive.mid)) => (@eq_subst.{((0) + 1)} @HeytingFive @h5_not_mid_prop x0 @HeytingFive.mid x2 x1))))

theorem h5_not_mid_of_sub : (∀ (x0 : @HeytingFive), (∀ (x1 : (@H5Sub x0)), (@h5_not_mid_prop x0))) :=
  (fun (x0 : @HeytingFive) => (fun (x1 : (@H5Sub x0)) => (@HeytingFive.rec.{0} (fun (x2 : @HeytingFive) => (∀ (x3 : (@H5Sub x2)), (@h5_not_mid_prop x2))) (fun (x2 : (@H5Sub @HeytingFive.bot)) => @True.intro) (fun (x2 : (@H5Sub @HeytingFive.left)) => @True.intro) (fun (x2 : (@H5Sub @HeytingFive.right)) => @True.intro) (fun (x2 : (@H5Sub @HeytingFive.mid)) => (x2 (@Eq.refl.{((0) + 1)} @HeytingFive @HeytingFive.mid))) (fun (x2 : (@H5Sub @HeytingFive.top)) => @True.intro) x0 x1)))

theorem h5_sub_closed_meet : (∀ (x0 : @HeytingFive), (∀ (x1 : @HeytingFive), (∀ (x2 : (@H5Sub x0)), (∀ (x3 : (@H5Sub x1)), (@H5Sub (@h5_meet x0 x1)))))) :=
  (fun (x0 : @HeytingFive) => (fun (x1 : @HeytingFive) => (fun (x2 : (@H5Sub x0)) => (fun (x3 : (@H5Sub x1)) => (@h5_sub_of_not_mid (@h5_meet x0 x1) (@HeytingFive.rec.{0} (fun (x4 : @HeytingFive) => (∀ (x5 : (@h5_not_mid_prop x4)), (∀ (x6 : (@h5_not_mid_prop x1)), (@h5_not_mid_prop (@h5_meet x4 x1))))) (fun (x4 : (@h5_not_mid_prop @HeytingFive.bot)) => (fun (x5 : (@h5_not_mid_prop x1)) => @True.intro)) (fun (x4 : (@h5_not_mid_prop @HeytingFive.left)) => (fun (x5 : (@h5_not_mid_prop x1)) => (@HeytingFive.rec.{0} (fun (x6 : @HeytingFive) => (∀ (x7 : (@h5_not_mid_prop x6)), (@h5_not_mid_prop (@h5_meet @HeytingFive.left x6)))) (fun (x6 : (@h5_not_mid_prop @HeytingFive.bot)) => @True.intro) (fun (x6 : (@h5_not_mid_prop @HeytingFive.left)) => @True.intro) (fun (x6 : (@h5_not_mid_prop @HeytingFive.right)) => @True.intro) (fun (x6 : (@h5_not_mid_prop @HeytingFive.mid)) => (@false_elim.{0} (@h5_not_mid_prop (@h5_meet @HeytingFive.left @HeytingFive.mid)) x6)) (fun (x6 : (@h5_not_mid_prop @HeytingFive.top)) => @True.intro) x1 x5))) (fun (x4 : (@h5_not_mid_prop @HeytingFive.right)) => (fun (x5 : (@h5_not_mid_prop x1)) => (@HeytingFive.rec.{0} (fun (x6 : @HeytingFive) => (∀ (x7 : (@h5_not_mid_prop x6)), (@h5_not_mid_prop (@h5_meet @HeytingFive.right x6)))) (fun (x6 : (@h5_not_mid_prop @HeytingFive.bot)) => @True.intro) (fun (x6 : (@h5_not_mid_prop @HeytingFive.left)) => @True.intro) (fun (x6 : (@h5_not_mid_prop @HeytingFive.right)) => @True.intro) (fun (x6 : (@h5_not_mid_prop @HeytingFive.mid)) => (@false_elim.{0} (@h5_not_mid_prop (@h5_meet @HeytingFive.right @HeytingFive.mid)) x6)) (fun (x6 : (@h5_not_mid_prop @HeytingFive.top)) => @True.intro) x1 x5))) (fun (x4 : (@h5_not_mid_prop @HeytingFive.mid)) => (fun (x5 : (@h5_not_mid_prop x1)) => (@false_elim.{0} (@h5_not_mid_prop (@h5_meet @HeytingFive.mid x1)) x4))) (fun (x4 : (@h5_not_mid_prop @HeytingFive.top)) => (fun (x5 : (@h5_not_mid_prop x1)) => x5)) x0 (@h5_not_mid_of_sub x0 x2) (@h5_not_mid_of_sub x1 x3)))))))

end
end DaoliKernelV2Export

end WenCone.h5_sub_closed_meet

namespace WenCone.h5_sub_closed_neg
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def Not : (∀ (x0 : (Sort 0)), (Sort 0)) :=
  (fun (x0 : (Sort 0)) => (∀ (x1 : x0), @False))

def false_elim.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : @False), x0)) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : @False) => (@False.rec.{u0} (fun (x2 : @False) => x0) x1)))

inductive True : (Sort 0) where
  | intro : @True

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

theorem eq_subst.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x2 x3)), (∀ (x5 : (x1 x2)), (x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (∀ (x1 : x0), (Sort 0))) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x2 x3)) => (fun (x5 : (x1 x2)) => (@Eq.rec.{0, u0} x0 x2 (fun (x6 : x0) => (fun (x7 : (@Eq.{u0} x0 x2 x6)) => (x1 x6))) x5 x3 x4)))))))

inductive HeytingFive : (Sort ((0) + 1)) where
  | bot : @HeytingFive
  | left : @HeytingFive
  | right : @HeytingFive
  | mid : @HeytingFive
  | top : @HeytingFive

def h5_neg : (∀ (x0 : @HeytingFive), @HeytingFive) :=
  (fun (x0 : @HeytingFive) => (@HeytingFive.rec.{((0) + 1)} (fun (x1 : @HeytingFive) => @HeytingFive) @HeytingFive.top @HeytingFive.right @HeytingFive.left @HeytingFive.bot @HeytingFive.bot x0))

def h5_not_mid_prop : (∀ (x0 : @HeytingFive), (Sort 0)) :=
  (fun (x0 : @HeytingFive) => (@HeytingFive.rec.{((0) + 1)} (fun (x1 : @HeytingFive) => (Sort 0)) @True @True @True @False @True x0))

def H5Sub : (∀ (x0 : @HeytingFive), (Sort 0)) :=
  (fun (x0 : @HeytingFive) => (@Not (@Eq.{((0) + 1)} @HeytingFive x0 @HeytingFive.mid)))

theorem h5_sub_of_not_mid : (∀ (x0 : @HeytingFive), (∀ (x1 : (@h5_not_mid_prop x0)), (@H5Sub x0))) :=
  (fun (x0 : @HeytingFive) => (fun (x1 : (@h5_not_mid_prop x0)) => (fun (x2 : (@Eq.{((0) + 1)} @HeytingFive x0 @HeytingFive.mid)) => (@eq_subst.{((0) + 1)} @HeytingFive @h5_not_mid_prop x0 @HeytingFive.mid x2 x1))))

theorem h5_not_mid_of_sub : (∀ (x0 : @HeytingFive), (∀ (x1 : (@H5Sub x0)), (@h5_not_mid_prop x0))) :=
  (fun (x0 : @HeytingFive) => (fun (x1 : (@H5Sub x0)) => (@HeytingFive.rec.{0} (fun (x2 : @HeytingFive) => (∀ (x3 : (@H5Sub x2)), (@h5_not_mid_prop x2))) (fun (x2 : (@H5Sub @HeytingFive.bot)) => @True.intro) (fun (x2 : (@H5Sub @HeytingFive.left)) => @True.intro) (fun (x2 : (@H5Sub @HeytingFive.right)) => @True.intro) (fun (x2 : (@H5Sub @HeytingFive.mid)) => (x2 (@Eq.refl.{((0) + 1)} @HeytingFive @HeytingFive.mid))) (fun (x2 : (@H5Sub @HeytingFive.top)) => @True.intro) x0 x1)))

theorem h5_sub_closed_neg : (∀ (x0 : @HeytingFive), (∀ (x1 : (@H5Sub x0)), (@H5Sub (@h5_neg x0)))) :=
  (fun (x0 : @HeytingFive) => (fun (x1 : (@H5Sub x0)) => (@h5_sub_of_not_mid (@h5_neg x0) (@HeytingFive.rec.{0} (fun (x2 : @HeytingFive) => (∀ (x3 : (@h5_not_mid_prop x2)), (@h5_not_mid_prop (@h5_neg x2)))) (fun (x2 : (@h5_not_mid_prop @HeytingFive.bot)) => @True.intro) (fun (x2 : (@h5_not_mid_prop @HeytingFive.left)) => @True.intro) (fun (x2 : (@h5_not_mid_prop @HeytingFive.right)) => @True.intro) (fun (x2 : (@h5_not_mid_prop @HeytingFive.mid)) => (@false_elim.{0} (@h5_not_mid_prop (@h5_neg @HeytingFive.mid)) x2)) (fun (x2 : (@h5_not_mid_prop @HeytingFive.top)) => @True.intro) x0 (@h5_not_mid_of_sub x0 x1)))))

end
end DaoliKernelV2Export

end WenCone.h5_sub_closed_neg

namespace WenCone.neutral_pair_gfp_viability
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

inductive And : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | intro : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (∀ (x3 : x1), (@And x0 x1)))))

theorem and_left : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x0))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x0) (fun (x3 : x0) => (fun (x4 : x1) => x3)) x2))))

theorem and_right : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x1))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x1) (fun (x3 : x0) => (fun (x4 : x1) => x4)) x2))))

inductive Exists.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (Sort 0))) where
  | intro : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : (x1 x2)), (@Exists x0 x1)))))

inductive OrderedScale.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (Sort ((u0) + 1))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (∀ (x2 : x0), (∀ (x3 : x0), x0))), (∀ (x3 : (∀ (x3 : x0), (∀ (x4 : x0), (Sort 0)))), (∀ (x4 : x0), (∀ (x5 : (∀ (x5 : x0), (x3 x5 x5))), (∀ (x6 : (∀ (x6 : x0), (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : (x3 x6 x7)), (∀ (x10 : (x3 x7 x8)), (x3 x6 x8))))))), (∀ (x7 : (∀ (x7 : x0), (@Eq.{((u0) + 1)} x0 (x2 x1 x7) x7))), (∀ (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x2 x8 x1) x8))), (∀ (x9 : (∀ (x9 : x0), (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : (x3 x9 x10)), (∀ (x14 : (x3 x11 x12)), (x3 (x2 x9 x11) (x2 x10 x12))))))))), (@OrderedScale x0)))))))))))

def scale_add.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), x0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{((u0) + 1), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => (∀ (x3 : x0), (∀ (x4 : x0), x0))) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x3))))))))) x1)))

def scale_le.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{(imax ((u0) + 1) (max ((u0) + 1) ((0) + 1))), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => (∀ (x3 : x0), (∀ (x4 : x0), (Sort 0)))) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x4))))))))) x1)))

theorem scale_le_refl.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (@scale_le.{u0} x0 x1 x2 x2)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (fun (x2 : x0) => (@OrderedScale.rec.{0, u0} x0 (fun (x3 : (@OrderedScale.{u0} x0)) => (@scale_le.{u0} x0 x3 x2 x2)) (fun (x3 : x0) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), x0))) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x0), (Sort 0)))) => (fun (x6 : x0) => (fun (x7 : (∀ (x7 : x0), (x5 x7 x7))) => (fun (x8 : (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : x0), (∀ (x11 : (x5 x8 x9)), (∀ (x12 : (x5 x9 x10)), (x5 x8 x10))))))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x4 x3 x9) x9))) => (fun (x10 : (∀ (x10 : x0), (@Eq.{((u0) + 1)} x0 (x4 x10 x3) x10))) => (fun (x11 : (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : x0), (∀ (x15 : (x5 x11 x12)), (∀ (x16 : (x5 x13 x14)), (x5 (x4 x11 x13) (x4 x12 x14))))))))) => (x7 x2)))))))))) x1))))

theorem scale_le_trans.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : (@scale_le.{u0} x0 x1 x2 x3)), (∀ (x6 : (@scale_le.{u0} x0 x1 x3 x4)), (@scale_le.{u0} x0 x1 x2 x4)))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : (@scale_le.{u0} x0 x1 x2 x3)) => (fun (x6 : (@scale_le.{u0} x0 x1 x3 x4)) => (@OrderedScale.rec.{0, u0} x0 (fun (x7 : (@OrderedScale.{u0} x0)) => (∀ (x8 : (@scale_le.{u0} x0 x7 x2 x3)), (∀ (x9 : (@scale_le.{u0} x0 x7 x3 x4)), (@scale_le.{u0} x0 x7 x2 x4)))) (fun (x7 : x0) => (fun (x8 : (∀ (x8 : x0), (∀ (x9 : x0), x0))) => (fun (x9 : (∀ (x9 : x0), (∀ (x10 : x0), (Sort 0)))) => (fun (x10 : x0) => (fun (x11 : (∀ (x11 : x0), (x9 x11 x11))) => (fun (x12 : (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : x0), (∀ (x15 : (x9 x12 x13)), (∀ (x16 : (x9 x13 x14)), (x9 x12 x14))))))) => (fun (x13 : (∀ (x13 : x0), (@Eq.{((u0) + 1)} x0 (x8 x7 x13) x13))) => (fun (x14 : (∀ (x14 : x0), (@Eq.{((u0) + 1)} x0 (x8 x14 x7) x14))) => (fun (x15 : (∀ (x15 : x0), (∀ (x16 : x0), (∀ (x17 : x0), (∀ (x18 : x0), (∀ (x19 : (x9 x15 x16)), (∀ (x20 : (x9 x17 x18)), (x9 (x8 x15 x17) (x8 x16 x18))))))))) => (x12 x2 x3 x4)))))))))) x1 x5 x6))))))))

theorem scale_add_le_add.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : x0), (∀ (x6 : (@scale_le.{u0} x0 x1 x2 x3)), (∀ (x7 : (@scale_le.{u0} x0 x1 x4 x5)), (@scale_le.{u0} x0 x1 (@scale_add.{u0} x0 x1 x2 x4) (@scale_add.{u0} x0 x1 x3 x5)))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : x0) => (fun (x6 : (@scale_le.{u0} x0 x1 x2 x3)) => (fun (x7 : (@scale_le.{u0} x0 x1 x4 x5)) => (@OrderedScale.rec.{0, u0} x0 (fun (x8 : (@OrderedScale.{u0} x0)) => (∀ (x9 : (@scale_le.{u0} x0 x8 x2 x3)), (∀ (x10 : (@scale_le.{u0} x0 x8 x4 x5)), (@scale_le.{u0} x0 x8 (@scale_add.{u0} x0 x8 x2 x4) (@scale_add.{u0} x0 x8 x3 x5))))) (fun (x8 : x0) => (fun (x9 : (∀ (x9 : x0), (∀ (x10 : x0), x0))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (Sort 0)))) => (fun (x11 : x0) => (fun (x12 : (∀ (x12 : x0), (x10 x12 x12))) => (fun (x13 : (∀ (x13 : x0), (∀ (x14 : x0), (∀ (x15 : x0), (∀ (x16 : (x10 x13 x14)), (∀ (x17 : (x10 x14 x15)), (x10 x13 x15))))))) => (fun (x14 : (∀ (x14 : x0), (@Eq.{((u0) + 1)} x0 (x9 x8 x14) x14))) => (fun (x15 : (∀ (x15 : x0), (@Eq.{((u0) + 1)} x0 (x9 x15 x8) x15))) => (fun (x16 : (∀ (x16 : x0), (∀ (x17 : x0), (∀ (x18 : x0), (∀ (x19 : x0), (∀ (x20 : (x10 x16 x17)), (∀ (x21 : (x10 x18 x19)), (x10 (x9 x16 x18) (x9 x17 x19))))))))) => (x16 x2 x3 x4 x5)))))))))) x1 x6 x7)))))))))

def RightCancellative.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (Sort 0))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : (@scale_le.{u0} x0 x1 (@scale_add.{u0} x0 x1 x2 x4) (@scale_add.{u0} x0 x1 x3 x4))), (@scale_le.{u0} x0 x1 x2 x3)))))))

def PostFixed.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (∀ (x3 : x0), (∀ (x4 : (x2 x3)), (x1 x2 x3))))))

def Gfp.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : x0), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : x0) => (@Exists.{((u0) + 1)} (∀ (x3 : x0), (Sort 0)) (fun (x3 : (∀ (x3 : x0), (Sort 0))) => (@And (@PostFixed.{u0} x0 x1 x3) (x3 x2)))))))

theorem gfp_coind.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : (@PostFixed.{u0} x0 x1 x2)), (∀ (x4 : x0), (∀ (x5 : (x2 x4)), (@Gfp.{u0} x0 x1 x4))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : (@PostFixed.{u0} x0 x1 x2)) => (fun (x4 : x0) => (fun (x5 : (x2 x4)) => (@Exists.intro.{((u0) + 1)} (∀ (x6 : x0), (Sort 0)) (fun (x6 : (∀ (x6 : x0), (Sort 0))) => (@And (@PostFixed.{u0} x0 x1 x6) (x6 x4))) x2 (@And.intro (@PostFixed.{u0} x0 x1 x2) (x2 x4) x3 x5))))))))

def Box.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : x0), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : x0) => (∀ (x4 : x0), (∀ (x5 : (x1 x3 x4)), (x2 x4)))))))

def Closed.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (∀ (x3 : x0), (∀ (x4 : (x2 x3)), (@Box.{u0} x0 x1 x2 x3))))))

def guardBoxOp.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (∀ (x4 : x0), (Sort 0)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : (∀ (x3 : x0), (Sort 0))) => (fun (x4 : x0) => (@And (x2 x4) (@Box.{u0} x0 x1 x3 x4)))))))

theorem closed_implies_gfp.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (∀ (x4 : (∀ (x4 : x0), (∀ (x5 : (x3 x4)), (x2 x4)))), (∀ (x5 : (@Closed.{u0} x0 x1 x3)), (∀ (x6 : x0), (∀ (x7 : (x3 x6)), (@Gfp.{u0} x0 (@guardBoxOp.{u0} x0 x1 x2) x6))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : (∀ (x3 : x0), (Sort 0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : (x3 x4)), (x2 x4)))) => (fun (x5 : (@Closed.{u0} x0 x1 x3)) => (fun (x6 : x0) => (fun (x7 : (x3 x6)) => (@gfp_coind.{u0} x0 (@guardBoxOp.{u0} x0 x1 x2) x3 (fun (x8 : x0) => (fun (x9 : (x3 x8)) => (@And.intro (x2 x8) (@Box.{u0} x0 x1 x3 x8) (x4 x8 x9) (x5 x8 x9)))) x6 x7)))))))))

theorem neutral_pair_gfp_viability.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : (Sort ((u1) + 1))), (∀ (x3 : (Sort ((u2) + 1))), (∀ (x4 : (∀ (x4 : x2), (∀ (x5 : x3), (∀ (x6 : x2), (Sort 0))))), (∀ (x5 : (∀ (x5 : x2), x0)), (∀ (x6 : (∀ (x6 : x2), (∀ (x7 : x3), x0))), (∀ (x7 : (∀ (x7 : x2), (∀ (x8 : x3), x0))), (∀ (x8 : (∀ (x8 : x2), (∀ (x9 : x3), (Sort 0)))), (∀ (x9 : (∀ (x9 : x2), (Sort 0))), (∀ (x10 : x0), (∀ (x11 : (∀ (x11 : x2), (∀ (x12 : x3), (∀ (x13 : x2), (∀ (x14 : (x4 x11 x12 x13)), (@scale_le.{u0} x0 x1 (@scale_add.{u0} x0 x1 (x5 x13) (x7 x11 x12)) (@scale_add.{u0} x0 x1 (x5 x11) (x6 x11 x12)))))))), (∀ (x12 : (@RightCancellative.{u0} x0 x1)), (∀ (x13 : (∀ (x13 : x2), (∀ (x14 : x3), (∀ (x15 : (x8 x13 x14)), (@scale_le.{u0} x0 x1 (x6 x13 x14) (x7 x13 x14)))))), (∀ (x14 : (∀ (x14 : x2), (∀ (x15 : (@scale_le.{u0} x0 x1 (x5 x14) x10)), (x9 x14)))), (∀ (x15 : x2), (∀ (x16 : (@scale_le.{u0} x0 x1 (x5 x15) x10)), (@Gfp.{u1} x2 (@guardBoxOp.{u1} x2 (fun (x17 : x2) => (fun (x18 : x2) => (@Exists.{((u2) + 1)} x3 (fun (x19 : x3) => (@And (x8 x17 x19) (x4 x17 x19 x18)))))) x9) x15)))))))))))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (fun (x2 : (Sort ((u1) + 1))) => (fun (x3 : (Sort ((u2) + 1))) => (fun (x4 : (∀ (x4 : x2), (∀ (x5 : x3), (∀ (x6 : x2), (Sort 0))))) => (fun (x5 : (∀ (x5 : x2), x0)) => (fun (x6 : (∀ (x6 : x2), (∀ (x7 : x3), x0))) => (fun (x7 : (∀ (x7 : x2), (∀ (x8 : x3), x0))) => (fun (x8 : (∀ (x8 : x2), (∀ (x9 : x3), (Sort 0)))) => (fun (x9 : (∀ (x9 : x2), (Sort 0))) => (fun (x10 : x0) => (fun (x11 : (∀ (x11 : x2), (∀ (x12 : x3), (∀ (x13 : x2), (∀ (x14 : (x4 x11 x12 x13)), (@scale_le.{u0} x0 x1 (@scale_add.{u0} x0 x1 (x5 x13) (x7 x11 x12)) (@scale_add.{u0} x0 x1 (x5 x11) (x6 x11 x12)))))))) => (fun (x12 : (@RightCancellative.{u0} x0 x1)) => (fun (x13 : (∀ (x13 : x2), (∀ (x14 : x3), (∀ (x15 : (x8 x13 x14)), (@scale_le.{u0} x0 x1 (x6 x13 x14) (x7 x13 x14)))))) => (fun (x14 : (∀ (x14 : x2), (∀ (x15 : (@scale_le.{u0} x0 x1 (x5 x14) x10)), (x9 x14)))) => (fun (x15 : x2) => (fun (x16 : (@scale_le.{u0} x0 x1 (x5 x15) x10)) => (@closed_implies_gfp.{u1} x2 (fun (x17 : x2) => (fun (x18 : x2) => (@Exists.{((u2) + 1)} x3 (fun (x19 : x3) => (@And (x8 x17 x19) (x4 x17 x19 x18)))))) x9 (fun (x17 : x2) => (@scale_le.{u0} x0 x1 (x5 x17) x10)) x14 (fun (x17 : x2) => (fun (x18 : (@scale_le.{u0} x0 x1 (x5 x17) x10)) => (fun (x19 : x2) => (fun (x20 : (@Exists.{((u2) + 1)} x3 (fun (x20 : x3) => (@And (x8 x17 x20) (x4 x17 x20 x19))))) => (@Exists.rec.{((u2) + 1)} x3 (fun (x21 : x3) => (@And (x8 x17 x21) (x4 x17 x21 x19))) (fun (x21 : (@Exists.{((u2) + 1)} x3 (fun (x21 : x3) => (@And (x8 x17 x21) (x4 x17 x21 x19))))) => (@scale_le.{u0} x0 x1 (x5 x19) x10)) (fun (x21 : x3) => (fun (x22 : ((fun (x22 : x3) => (@And (x8 x17 x22) (x4 x17 x22 x19))) x21)) => (@scale_le_trans.{u0} x0 x1 (x5 x19) (x5 x17) x10 (x12 (x5 x19) (x5 x17) (x7 x17 x21) (@scale_le_trans.{u0} x0 x1 (@scale_add.{u0} x0 x1 (x5 x19) (x7 x17 x21)) (@scale_add.{u0} x0 x1 (x5 x17) (x6 x17 x21)) (@scale_add.{u0} x0 x1 (x5 x17) (x7 x17 x21)) (x11 x17 x21 x19 (@and_right (x8 x17 x21) (x4 x17 x21 x19) x22)) (@scale_add_le_add.{u0} x0 x1 (x5 x17) (x5 x17) (x6 x17 x21) (x7 x17 x21) (@scale_le_refl.{u0} x0 x1 (x5 x17)) (x13 x17 x21 (@and_left (x8 x17 x21) (x4 x17 x21 x19) x22))))) x18))) x20))))) x15 x16))))))))))))))))))

end
end DaoliKernelV2Export

end WenCone.neutral_pair_gfp_viability

namespace WenCone.passive_closed_not_entails_surgical
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def Not : (∀ (x0 : (Sort 0)), (Sort 0)) :=
  (fun (x0 : (Sort 0)) => (∀ (x1 : x0), @False))

inductive True : (Sort 0) where
  | intro : @True

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

theorem eq_subst.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x2 x3)), (∀ (x5 : (x1 x2)), (x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (∀ (x1 : x0), (Sort 0))) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x2 x3)) => (fun (x5 : (x1 x2)) => (@Eq.rec.{0, u0} x0 x2 (fun (x6 : x0) => (fun (x7 : (@Eq.{u0} x0 x2 x6)) => (x1 x6))) x5 x3 x4)))))))

theorem eq_symm.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : (@Eq.{u0} x0 x1 x2)), (@Eq.{u0} x0 x2 x1))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : (@Eq.{u0} x0 x1 x2)) => (@eq_subst.{u0} x0 (fun (x4 : x0) => (@Eq.{u0} x0 x4 x1)) x1 x2 x3 (@Eq.refl.{u0} x0 x1))))))

theorem eq_congr_arg.{u0, u1} : (∀ (x0 : (Sort u0)), (∀ (x1 : (Sort u1)), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : (@Eq.{u0} x0 x3 x4)), (@Eq.{u1} x1 (x2 x3) (x2 x4)))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (Sort u1)) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : (@Eq.{u0} x0 x3 x4)) => (@eq_subst.{u0} x0 (fun (x6 : x0) => (@Eq.{u1} x1 (x2 x3) (x2 x6))) x3 x4 x5 (@Eq.refl.{u1} x1 (x2 x3)))))))))

inductive Bool : (Sort ((0) + 1)) where
  | true : @Bool
  | false : @Bool

def bool_is_true : (∀ (x0 : @Bool), (Sort 0)) :=
  (fun (x0 : @Bool) => (@Bool.rec.{((0) + 1)} (fun (x1 : @Bool) => (Sort 0)) @True @False x0))

theorem true_ne_false : (@Not (@Eq.{((0) + 1)} @Bool @Bool.true @Bool.false)) :=
  (fun (x0 : (@Eq.{((0) + 1)} @Bool @Bool.true @Bool.false)) => (@eq_subst.{((0) + 1)} @Bool @bool_is_true @Bool.true @Bool.false x0 @True.intro))

inductive And : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | intro : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (∀ (x3 : x1), (@And x0 x1)))))

inductive Prod.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (Sort (((max u0 u1)) + 1)))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : x0), (∀ (x3 : x1), (@Prod x0 x1)))))

def prod_fst.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (@Prod.{u0, u1} x0 x1)), x0))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (@Prod.{u0, u1} x0 x1)) => (@Prod.rec.{((u0) + 1), u0, u1} x0 x1 (fun (x3 : (@Prod.{u0, u1} x0 x1)) => x0) (fun (x3 : x0) => (fun (x4 : x1) => x3)) x2))))

def prod_snd.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (@Prod.{u0, u1} x0 x1)), x1))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (@Prod.{u0, u1} x0 x1)) => (@Prod.rec.{((u1) + 1), u0, u1} x0 x1 (fun (x3 : (@Prod.{u0, u1} x0 x1)) => x1) (fun (x3 : x0) => (fun (x4 : x1) => x4)) x2))))

def chan_mech_step : (∀ (x0 : (∀ (x0 : @Bool), @Bool)), (∀ (x1 : (∀ (x1 : @Bool), (∀ (x2 : @Bool), @Bool))), (∀ (x2 : (@Prod.{0, 0} @Bool @Bool)), (@Prod.{0, 0} @Bool @Bool)))) :=
  (fun (x0 : (∀ (x0 : @Bool), @Bool)) => (fun (x1 : (∀ (x1 : @Bool), (∀ (x2 : @Bool), @Bool))) => (fun (x2 : (@Prod.{0, 0} @Bool @Bool)) => (let x3 : @Bool := (x0 (@prod_fst.{0, 0} @Bool @Bool x2)); (@Prod.mk.{0, 0} @Bool @Bool x3 (x1 (@prod_fst.{0, 0} @Bool @Bool x2) x3))))))

def y_from_fst : (∀ (x0 : @Bool), (∀ (x1 : @Bool), @Bool)) :=
  (fun (x0 : @Bool) => (fun (x1 : @Bool) => x0))

def y_from_snd : (∀ (x0 : @Bool), (∀ (x1 : @Bool), @Bool)) :=
  (fun (x0 : @Bool) => (fun (x1 : @Bool) => x1))

theorem passive_closed_not_entails_surgical : (@And (∀ (x0 : (@Prod.{0, 0} @Bool @Bool)), (@Eq.{((0) + 1)} (@Prod.{0, 0} @Bool @Bool) (@chan_mech_step (fun (x1 : @Bool) => x1) @y_from_fst x0) (@chan_mech_step (fun (x1 : @Bool) => x1) @y_from_snd x0))) (@And (∀ (x0 : (@Prod.{0, 0} @Bool @Bool)), (∀ (x1 : (@Prod.{0, 0} @Bool @Bool)), (∀ (x2 : (@Eq.{((0) + 1)} @Bool (@prod_fst.{0, 0} @Bool @Bool x0) (@prod_fst.{0, 0} @Bool @Bool x1))), (@Eq.{((0) + 1)} @Bool (@prod_snd.{0, 0} @Bool @Bool (@chan_mech_step (fun (x3 : @Bool) => x3) @y_from_fst x0)) (@prod_snd.{0, 0} @Bool @Bool (@chan_mech_step (fun (x3 : @Bool) => x3) @y_from_fst x1)))))) (@Not (@Eq.{((0) + 1)} (@Prod.{0, 0} @Bool @Bool) (@chan_mech_step (fun (x0 : @Bool) => @Bool.true) @y_from_fst (@Prod.mk.{0, 0} @Bool @Bool @Bool.false @Bool.false)) (@chan_mech_step (fun (x0 : @Bool) => @Bool.true) @y_from_snd (@Prod.mk.{0, 0} @Bool @Bool @Bool.false @Bool.false)))))) :=
  (@And.intro (∀ (x0 : (@Prod.{0, 0} @Bool @Bool)), (@Eq.{((0) + 1)} (@Prod.{0, 0} @Bool @Bool) (@chan_mech_step (fun (x1 : @Bool) => x1) @y_from_fst x0) (@chan_mech_step (fun (x1 : @Bool) => x1) @y_from_snd x0))) (@And (∀ (x0 : (@Prod.{0, 0} @Bool @Bool)), (∀ (x1 : (@Prod.{0, 0} @Bool @Bool)), (∀ (x2 : (@Eq.{((0) + 1)} @Bool (@prod_fst.{0, 0} @Bool @Bool x0) (@prod_fst.{0, 0} @Bool @Bool x1))), (@Eq.{((0) + 1)} @Bool (@prod_snd.{0, 0} @Bool @Bool (@chan_mech_step (fun (x3 : @Bool) => x3) @y_from_fst x0)) (@prod_snd.{0, 0} @Bool @Bool (@chan_mech_step (fun (x3 : @Bool) => x3) @y_from_fst x1)))))) (@Not (@Eq.{((0) + 1)} (@Prod.{0, 0} @Bool @Bool) (@chan_mech_step (fun (x0 : @Bool) => @Bool.true) @y_from_fst (@Prod.mk.{0, 0} @Bool @Bool @Bool.false @Bool.false)) (@chan_mech_step (fun (x0 : @Bool) => @Bool.true) @y_from_snd (@Prod.mk.{0, 0} @Bool @Bool @Bool.false @Bool.false))))) (fun (x0 : (@Prod.{0, 0} @Bool @Bool)) => (@Eq.refl.{((0) + 1)} (@Prod.{0, 0} @Bool @Bool) (@chan_mech_step (fun (x1 : @Bool) => x1) @y_from_fst x0))) (@And.intro (∀ (x0 : (@Prod.{0, 0} @Bool @Bool)), (∀ (x1 : (@Prod.{0, 0} @Bool @Bool)), (∀ (x2 : (@Eq.{((0) + 1)} @Bool (@prod_fst.{0, 0} @Bool @Bool x0) (@prod_fst.{0, 0} @Bool @Bool x1))), (@Eq.{((0) + 1)} @Bool (@prod_snd.{0, 0} @Bool @Bool (@chan_mech_step (fun (x3 : @Bool) => x3) @y_from_fst x0)) (@prod_snd.{0, 0} @Bool @Bool (@chan_mech_step (fun (x3 : @Bool) => x3) @y_from_fst x1)))))) (@Not (@Eq.{((0) + 1)} (@Prod.{0, 0} @Bool @Bool) (@chan_mech_step (fun (x0 : @Bool) => @Bool.true) @y_from_fst (@Prod.mk.{0, 0} @Bool @Bool @Bool.false @Bool.false)) (@chan_mech_step (fun (x0 : @Bool) => @Bool.true) @y_from_snd (@Prod.mk.{0, 0} @Bool @Bool @Bool.false @Bool.false)))) (fun (x0 : (@Prod.{0, 0} @Bool @Bool)) => (fun (x1 : (@Prod.{0, 0} @Bool @Bool)) => (fun (x2 : (@Eq.{((0) + 1)} @Bool (@prod_fst.{0, 0} @Bool @Bool x0) (@prod_fst.{0, 0} @Bool @Bool x1))) => x2))) (fun (x0 : (@Eq.{((0) + 1)} (@Prod.{0, 0} @Bool @Bool) (@Prod.mk.{0, 0} @Bool @Bool @Bool.true @Bool.false) (@Prod.mk.{0, 0} @Bool @Bool @Bool.true @Bool.true))) => (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true (@eq_congr_arg.{((0) + 1), ((0) + 1)} (@Prod.{0, 0} @Bool @Bool) @Bool (@prod_snd.{0, 0} @Bool @Bool) (@Prod.mk.{0, 0} @Bool @Bool @Bool.true @Bool.false) (@Prod.mk.{0, 0} @Bool @Bool @Bool.true @Bool.true) x0))))))

end
end DaoliKernelV2Export

end WenCone.passive_closed_not_entails_surgical

namespace WenCone.total_refutes_crossed_relations
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def Not : (∀ (x0 : (Sort 0)), (Sort 0)) :=
  (fun (x0 : (Sort 0)) => (∀ (x1 : x0), @False))

inductive Or : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | inl : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (@Or x0 x1))))
  | inr : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x1), (@Or x0 x1))))

theorem total_refutes_crossed_relations.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (∀ (x2 : x0), (∀ (x3 : x1), (Sort 0)))), (∀ (x3 : (∀ (x3 : x1), (∀ (x4 : x1), (Sort 0)))), (∀ (x4 : (∀ (x4 : x1), (∀ (x5 : x1), (@Or (x3 x4 x5) (x3 x5 x4))))), (∀ (x5 : x0), (∀ (x6 : x0), (∀ (x7 : x1), (∀ (x8 : x1), (∀ (x9 : (x2 x5 x7)), (∀ (x10 : (@Not (x2 x5 x8))), (∀ (x11 : (x2 x6 x8)), (∀ (x12 : (@Not (x2 x6 x7))), (@Not (∀ (x13 : x1), (∀ (x14 : x1), (∀ (x15 : (x3 x13 x14)), (∀ (x16 : x0), (∀ (x17 : (x2 x16 x13)), (x2 x16 x14)))))))))))))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (∀ (x2 : x0), (∀ (x3 : x1), (Sort 0)))) => (fun (x3 : (∀ (x3 : x1), (∀ (x4 : x1), (Sort 0)))) => (fun (x4 : (∀ (x4 : x1), (∀ (x5 : x1), (@Or (x3 x4 x5) (x3 x5 x4))))) => (fun (x5 : x0) => (fun (x6 : x0) => (fun (x7 : x1) => (fun (x8 : x1) => (fun (x9 : (x2 x5 x7)) => (fun (x10 : (@Not (x2 x5 x8))) => (fun (x11 : (x2 x6 x8)) => (fun (x12 : (@Not (x2 x6 x7))) => (fun (x13 : (∀ (x13 : x1), (∀ (x14 : x1), (∀ (x15 : (x3 x13 x14)), (∀ (x16 : x0), (∀ (x17 : (x2 x16 x13)), (x2 x16 x14))))))) => (@Or.rec (x3 x7 x8) (x3 x8 x7) (fun (x14 : (@Or (x3 x7 x8) (x3 x8 x7))) => @False) (fun (x14 : (x3 x7 x8)) => (x10 (x13 x7 x8 x14 x5 x9))) (fun (x14 : (x3 x8 x7)) => (x12 (x13 x8 x7 x14 x6 x11))) (x4 x7 x8))))))))))))))))

end
end DaoliKernelV2Export

end WenCone.total_refutes_crossed_relations

namespace WenCone.ambient_sidechannel_tear
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def Not : (∀ (x0 : (Sort 0)), (Sort 0)) :=
  (fun (x0 : (Sort 0)) => (∀ (x1 : x0), @False))

inductive True : (Sort 0) where
  | intro : @True

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

theorem eq_subst.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x2 x3)), (∀ (x5 : (x1 x2)), (x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (∀ (x1 : x0), (Sort 0))) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x2 x3)) => (fun (x5 : (x1 x2)) => (@Eq.rec.{0, u0} x0 x2 (fun (x6 : x0) => (fun (x7 : (@Eq.{u0} x0 x2 x6)) => (x1 x6))) x5 x3 x4)))))))

theorem eq_symm.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : (@Eq.{u0} x0 x1 x2)), (@Eq.{u0} x0 x2 x1))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : (@Eq.{u0} x0 x1 x2)) => (@eq_subst.{u0} x0 (fun (x4 : x0) => (@Eq.{u0} x0 x4 x1)) x1 x2 x3 (@Eq.refl.{u0} x0 x1))))))

theorem eq_trans.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x1 x2)), (∀ (x5 : (@Eq.{u0} x0 x2 x3)), (@Eq.{u0} x0 x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x1 x2)) => (fun (x5 : (@Eq.{u0} x0 x2 x3)) => (@eq_subst.{u0} x0 (fun (x6 : x0) => (@Eq.{u0} x0 x1 x6)) x2 x3 x5 x4)))))))

theorem eq_congr_arg.{u0, u1} : (∀ (x0 : (Sort u0)), (∀ (x1 : (Sort u1)), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : (@Eq.{u0} x0 x3 x4)), (@Eq.{u1} x1 (x2 x3) (x2 x4)))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (Sort u1)) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : (@Eq.{u0} x0 x3 x4)) => (@eq_subst.{u0} x0 (fun (x6 : x0) => (@Eq.{u1} x1 (x2 x3) (x2 x6))) x3 x4 x5 (@Eq.refl.{u1} x1 (x2 x3)))))))))

inductive Bool : (Sort ((0) + 1)) where
  | true : @Bool
  | false : @Bool

def bool_is_true : (∀ (x0 : @Bool), (Sort 0)) :=
  (fun (x0 : @Bool) => (@Bool.rec.{((0) + 1)} (fun (x1 : @Bool) => (Sort 0)) @True @False x0))

theorem true_ne_false : (@Not (@Eq.{((0) + 1)} @Bool @Bool.true @Bool.false)) :=
  (fun (x0 : (@Eq.{((0) + 1)} @Bool @Bool.true @Bool.false)) => (@eq_subst.{((0) + 1)} @Bool @bool_is_true @Bool.true @Bool.false x0 @True.intro))

def bool_neg : (∀ (x0 : @Bool), @Bool) :=
  (fun (x0 : @Bool) => (@Bool.rec.{((0) + 1)} (fun (x1 : @Bool) => @Bool) @Bool.false @Bool.true x0))

def bool_and : (∀ (x0 : @Bool), (∀ (x1 : @Bool), @Bool)) :=
  (fun (x0 : @Bool) => (fun (x1 : @Bool) => (@Bool.rec.{((0) + 1)} (fun (x2 : @Bool) => @Bool) x1 @Bool.false x0)))

inductive And : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | intro : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (∀ (x3 : x1), (@And x0 x1)))))

theorem and_left : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x0))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x0) (fun (x3 : x0) => (fun (x4 : x1) => x3)) x2))))

theorem and_right : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x1))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x1) (fun (x3 : x0) => (fun (x4 : x1) => x4)) x2))))

inductive Prod.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (Sort (((max u0 u1)) + 1)))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : x0), (∀ (x3 : x1), (@Prod x0 x1)))))

def prod_fst.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (@Prod.{u0, u1} x0 x1)), x0))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (@Prod.{u0, u1} x0 x1)) => (@Prod.rec.{((u0) + 1), u0, u1} x0 x1 (fun (x3 : (@Prod.{u0, u1} x0 x1)) => x0) (fun (x3 : x0) => (fun (x4 : x1) => x3)) x2))))

def prod_snd.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (@Prod.{u0, u1} x0 x1)), x1))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (@Prod.{u0, u1} x0 x1)) => (@Prod.rec.{((u1) + 1), u0, u1} x0 x1 (fun (x3 : (@Prod.{u0, u1} x0 x1)) => x1) (fun (x3 : x0) => (fun (x4 : x1) => x4)) x2))))

inductive Exists.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (Sort 0))) where
  | intro : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : (x1 x2)), (@Exists x0 x1)))))

def PostFixed.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (∀ (x3 : x0), (∀ (x4 : (x2 x3)), (x1 x2 x3))))))

def Gfp.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : x0), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : x0) => (@Exists.{((u0) + 1)} (∀ (x3 : x0), (Sort 0)) (fun (x3 : (∀ (x3 : x0), (Sort 0))) => (@And (@PostFixed.{u0} x0 x1 x3) (x3 x2)))))))

theorem gfp_coind.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : (@PostFixed.{u0} x0 x1 x2)), (∀ (x4 : x0), (∀ (x5 : (x2 x4)), (@Gfp.{u0} x0 x1 x4))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : (@PostFixed.{u0} x0 x1 x2)) => (fun (x4 : x0) => (fun (x5 : (x2 x4)) => (@Exists.intro.{((u0) + 1)} (∀ (x6 : x0), (Sort 0)) (fun (x6 : (∀ (x6 : x0), (Sort 0))) => (@And (@PostFixed.{u0} x0 x1 x6) (x6 x4))) x2 (@And.intro (@PostFixed.{u0} x0 x1 x2) (x2 x4) x3 x5))))))))

def Box.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : x0), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : x0) => (∀ (x4 : x0), (∀ (x5 : (x1 x3 x4)), (x2 x4)))))))

def Closed.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (∀ (x3 : x0), (∀ (x4 : (x2 x3)), (@Box.{u0} x0 x1 x2 x3))))))

def guardBoxOp.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (∀ (x4 : x0), (Sort 0)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : (∀ (x3 : x0), (Sort 0))) => (fun (x4 : x0) => (@And (x2 x4) (@Box.{u0} x0 x1 x3 x4)))))))

theorem closed_implies_gfp.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (∀ (x4 : (∀ (x4 : x0), (∀ (x5 : (x3 x4)), (x2 x4)))), (∀ (x5 : (@Closed.{u0} x0 x1 x3)), (∀ (x6 : x0), (∀ (x7 : (x3 x6)), (@Gfp.{u0} x0 (@guardBoxOp.{u0} x0 x1 x2) x6))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : (∀ (x3 : x0), (Sort 0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : (x3 x4)), (x2 x4)))) => (fun (x5 : (@Closed.{u0} x0 x1 x3)) => (fun (x6 : x0) => (fun (x7 : (x3 x6)) => (@gfp_coind.{u0} x0 (@guardBoxOp.{u0} x0 x1 x2) x3 (fun (x8 : x0) => (fun (x9 : (x3 x8)) => (@And.intro (x2 x8) (@Box.{u0} x0 x1 x3 x8) (x4 x8 x9) (x5 x8 x9)))) x6 x7)))))))))

def side_step_s : (∀ (x0 : @Bool), (∀ (x1 : @Bool), (Sort 0))) :=
  (fun (x0 : @Bool) => (fun (x1 : @Bool) => (@Eq.{((0) + 1)} @Bool x1 x0)))

def side_step_t : (∀ (x0 : (@Prod.{0, 0} @Bool @Bool)), (∀ (x1 : (@Prod.{0, 0} @Bool @Bool)), (Sort 0))) :=
  (fun (x0 : (@Prod.{0, 0} @Bool @Bool)) => (fun (x1 : (@Prod.{0, 0} @Bool @Bool)) => (@And (@Eq.{((0) + 1)} @Bool (@prod_fst.{0, 0} @Bool @Bool x1) (@bool_and (@prod_fst.{0, 0} @Bool @Bool x0) (@bool_neg (@prod_snd.{0, 0} @Bool @Bool x0)))) (@Eq.{((0) + 1)} @Bool (@prod_snd.{0, 0} @Bool @Bool x1) (@bool_neg (@prod_snd.{0, 0} @Bool @Bool x0))))))

def side_emb : (∀ (x0 : @Bool), (@Prod.{0, 0} @Bool @Bool)) :=
  (fun (x0 : @Bool) => (@Prod.mk.{0, 0} @Bool @Bool x0 @Bool.false))

def side_read : (∀ (x0 : (@Prod.{0, 0} @Bool @Bool)), @Bool) :=
  (fun (x0 : (@Prod.{0, 0} @Bool @Bool)) => (@prod_fst.{0, 0} @Bool @Bool x0))

def side_guard : (∀ (x0 : @Bool), (Sort 0)) :=
  (fun (x0 : @Bool) => (@Eq.{((0) + 1)} @Bool x0 @Bool.true))

theorem ambient_sidechannel_tear : (@And (∀ (x0 : @Bool), (∀ (x1 : @Bool), (∀ (x2 : (@Eq.{((0) + 1)} (@Prod.{0, 0} @Bool @Bool) (@side_emb x0) (@side_emb x1))), (@Eq.{((0) + 1)} @Bool x0 x1)))) (@And (@Closed.{0} @Bool @side_step_s @side_guard) (@And (@Gfp.{0} @Bool (@guardBoxOp.{0} @Bool @side_step_s @side_guard) @Bool.true) (@And (@Not (@Closed.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t (fun (x0 : (@Prod.{0, 0} @Bool @Bool)) => (@side_guard (@side_read x0))))) (@Not (@Gfp.{0} (@Prod.{0, 0} @Bool @Bool) (@guardBoxOp.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t (fun (x0 : (@Prod.{0, 0} @Bool @Bool)) => (@side_guard (@side_read x0)))) (@side_emb @Bool.true))))))) :=
  (@And.intro (∀ (x0 : @Bool), (∀ (x1 : @Bool), (∀ (x2 : (@Eq.{((0) + 1)} (@Prod.{0, 0} @Bool @Bool) (@side_emb x0) (@side_emb x1))), (@Eq.{((0) + 1)} @Bool x0 x1)))) (@And (@Closed.{0} @Bool @side_step_s @side_guard) (@And (@Gfp.{0} @Bool (@guardBoxOp.{0} @Bool @side_step_s @side_guard) @Bool.true) (@And (@Not (@Closed.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t (fun (x0 : (@Prod.{0, 0} @Bool @Bool)) => (@side_guard (@side_read x0))))) (@Not (@Gfp.{0} (@Prod.{0, 0} @Bool @Bool) (@guardBoxOp.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t (fun (x0 : (@Prod.{0, 0} @Bool @Bool)) => (@side_guard (@side_read x0)))) (@side_emb @Bool.true)))))) (fun (x0 : @Bool) => (fun (x1 : @Bool) => (fun (x2 : (@Eq.{((0) + 1)} (@Prod.{0, 0} @Bool @Bool) (@side_emb x0) (@side_emb x1))) => (@eq_congr_arg.{((0) + 1), ((0) + 1)} (@Prod.{0, 0} @Bool @Bool) @Bool @side_read (@side_emb x0) (@side_emb x1) x2)))) (@And.intro (@Closed.{0} @Bool @side_step_s @side_guard) (@And (@Gfp.{0} @Bool (@guardBoxOp.{0} @Bool @side_step_s @side_guard) @Bool.true) (@And (@Not (@Closed.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t (fun (x0 : (@Prod.{0, 0} @Bool @Bool)) => (@side_guard (@side_read x0))))) (@Not (@Gfp.{0} (@Prod.{0, 0} @Bool @Bool) (@guardBoxOp.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t (fun (x0 : (@Prod.{0, 0} @Bool @Bool)) => (@side_guard (@side_read x0)))) (@side_emb @Bool.true))))) (fun (x0 : @Bool) => (fun (x1 : (@side_guard x0)) => (fun (x2 : @Bool) => (fun (x3 : (@side_step_s x0 x2)) => (@eq_trans.{((0) + 1)} @Bool x2 x0 @Bool.true x3 x1))))) (@And.intro (@Gfp.{0} @Bool (@guardBoxOp.{0} @Bool @side_step_s @side_guard) @Bool.true) (@And (@Not (@Closed.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t (fun (x0 : (@Prod.{0, 0} @Bool @Bool)) => (@side_guard (@side_read x0))))) (@Not (@Gfp.{0} (@Prod.{0, 0} @Bool @Bool) (@guardBoxOp.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t (fun (x0 : (@Prod.{0, 0} @Bool @Bool)) => (@side_guard (@side_read x0)))) (@side_emb @Bool.true)))) (@closed_implies_gfp.{0} @Bool @side_step_s @side_guard @side_guard (fun (x0 : @Bool) => (fun (x1 : (@side_guard x0)) => x1)) (fun (x0 : @Bool) => (fun (x1 : (@side_guard x0)) => (fun (x2 : @Bool) => (fun (x3 : (@side_step_s x0 x2)) => (@eq_trans.{((0) + 1)} @Bool x2 x0 @Bool.true x3 x1))))) @Bool.true (@Eq.refl.{((0) + 1)} @Bool @Bool.true)) (@And.intro (@Not (@Closed.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t (fun (x0 : (@Prod.{0, 0} @Bool @Bool)) => (@side_guard (@side_read x0))))) (@Not (@Gfp.{0} (@Prod.{0, 0} @Bool @Bool) (@guardBoxOp.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t (fun (x0 : (@Prod.{0, 0} @Bool @Bool)) => (@side_guard (@side_read x0)))) (@side_emb @Bool.true))) (fun (x0 : (@Closed.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t (fun (x0 : (@Prod.{0, 0} @Bool @Bool)) => (@side_guard (@side_read x0))))) => (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true (x0 (@Prod.mk.{0, 0} @Bool @Bool @Bool.true @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@Prod.mk.{0, 0} @Bool @Bool @Bool.false @Bool.false) (@And.intro (@Eq.{((0) + 1)} @Bool @Bool.false @Bool.false) (@Eq.{((0) + 1)} @Bool @Bool.false @Bool.false) (@Eq.refl.{((0) + 1)} @Bool @Bool.false) (@Eq.refl.{((0) + 1)} @Bool @Bool.false)))))) (fun (x0 : (@Gfp.{0} (@Prod.{0, 0} @Bool @Bool) (@guardBoxOp.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t (fun (x0 : (@Prod.{0, 0} @Bool @Bool)) => (@side_guard (@side_read x0)))) (@side_emb @Bool.true))) => (@Exists.rec.{((0) + 1)} (∀ (x1 : (@Prod.{0, 0} @Bool @Bool)), (Sort 0)) (fun (x1 : (∀ (x1 : (@Prod.{0, 0} @Bool @Bool)), (Sort 0))) => (@And (@PostFixed.{0} (@Prod.{0, 0} @Bool @Bool) (@guardBoxOp.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t (fun (x2 : (@Prod.{0, 0} @Bool @Bool)) => (@side_guard (@side_read x2)))) x1) (x1 (@side_emb @Bool.true)))) (fun (x1 : (@Gfp.{0} (@Prod.{0, 0} @Bool @Bool) (@guardBoxOp.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t (fun (x1 : (@Prod.{0, 0} @Bool @Bool)) => (@side_guard (@side_read x1)))) (@side_emb @Bool.true))) => @False) (fun (x1 : (∀ (x1 : (@Prod.{0, 0} @Bool @Bool)), (Sort 0))) => (fun (x2 : ((fun (x2 : (∀ (x2 : (@Prod.{0, 0} @Bool @Bool)), (Sort 0))) => (@And (@PostFixed.{0} (@Prod.{0, 0} @Bool @Bool) (@guardBoxOp.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t (fun (x3 : (@Prod.{0, 0} @Bool @Bool)) => (@side_guard (@side_read x3)))) x2) (x2 (@side_emb @Bool.true)))) x1)) => (let x3 : (x1 (@Prod.mk.{0, 0} @Bool @Bool @Bool.true @Bool.false)) := (@and_right (@PostFixed.{0} (@Prod.{0, 0} @Bool @Bool) (@guardBoxOp.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t (fun (x3 : (@Prod.{0, 0} @Bool @Bool)) => (@side_guard (@side_read x3)))) x1) (x1 (@side_emb @Bool.true)) x2); (let x4 : (@PostFixed.{0} (@Prod.{0, 0} @Bool @Bool) (@guardBoxOp.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t (fun (x4 : (@Prod.{0, 0} @Bool @Bool)) => (@side_guard (@side_read x4)))) x1) := (@and_left (@PostFixed.{0} (@Prod.{0, 0} @Bool @Bool) (@guardBoxOp.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t (fun (x4 : (@Prod.{0, 0} @Bool @Bool)) => (@side_guard (@side_read x4)))) x1) (x1 (@side_emb @Bool.true)) x2); (let x5 : (x1 (@Prod.mk.{0, 0} @Bool @Bool @Bool.true @Bool.true)) := (@and_right (@side_guard (@side_read (@Prod.mk.{0, 0} @Bool @Bool @Bool.true @Bool.false))) (@Box.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t x1 (@Prod.mk.{0, 0} @Bool @Bool @Bool.true @Bool.false)) (x4 (@Prod.mk.{0, 0} @Bool @Bool @Bool.true @Bool.false) x3) (@Prod.mk.{0, 0} @Bool @Bool @Bool.true @Bool.true) (@And.intro (@Eq.{((0) + 1)} @Bool @Bool.true @Bool.true) (@Eq.{((0) + 1)} @Bool @Bool.true @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true) (@Eq.refl.{((0) + 1)} @Bool @Bool.true))); (let x6 : (x1 (@Prod.mk.{0, 0} @Bool @Bool @Bool.false @Bool.false)) := (@and_right (@side_guard (@side_read (@Prod.mk.{0, 0} @Bool @Bool @Bool.true @Bool.true))) (@Box.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t x1 (@Prod.mk.{0, 0} @Bool @Bool @Bool.true @Bool.true)) (x4 (@Prod.mk.{0, 0} @Bool @Bool @Bool.true @Bool.true) x5) (@Prod.mk.{0, 0} @Bool @Bool @Bool.false @Bool.false) (@And.intro (@Eq.{((0) + 1)} @Bool @Bool.false @Bool.false) (@Eq.{((0) + 1)} @Bool @Bool.false @Bool.false) (@Eq.refl.{((0) + 1)} @Bool @Bool.false) (@Eq.refl.{((0) + 1)} @Bool @Bool.false))); (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true (@and_left (@side_guard (@side_read (@Prod.mk.{0, 0} @Bool @Bool @Bool.false @Bool.false))) (@Box.{0} (@Prod.{0, 0} @Bool @Bool) @side_step_t x1 (@Prod.mk.{0, 0} @Bool @Bool @Bool.false @Bool.false)) (x4 (@Prod.mk.{0, 0} @Bool @Bool @Bool.false @Bool.false) x6)))))))))) x0))))))

end
end DaoliKernelV2Export

end WenCone.ambient_sidechannel_tear

namespace WenCone.bool_ne_neg_self
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def Not : (∀ (x0 : (Sort 0)), (Sort 0)) :=
  (fun (x0 : (Sort 0)) => (∀ (x1 : x0), @False))

inductive True : (Sort 0) where
  | intro : @True

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

theorem eq_subst.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x2 x3)), (∀ (x5 : (x1 x2)), (x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (∀ (x1 : x0), (Sort 0))) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x2 x3)) => (fun (x5 : (x1 x2)) => (@Eq.rec.{0, u0} x0 x2 (fun (x6 : x0) => (fun (x7 : (@Eq.{u0} x0 x2 x6)) => (x1 x6))) x5 x3 x4)))))))

theorem eq_symm.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : (@Eq.{u0} x0 x1 x2)), (@Eq.{u0} x0 x2 x1))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : (@Eq.{u0} x0 x1 x2)) => (@eq_subst.{u0} x0 (fun (x4 : x0) => (@Eq.{u0} x0 x4 x1)) x1 x2 x3 (@Eq.refl.{u0} x0 x1))))))

inductive Bool : (Sort ((0) + 1)) where
  | true : @Bool
  | false : @Bool

def bool_is_true : (∀ (x0 : @Bool), (Sort 0)) :=
  (fun (x0 : @Bool) => (@Bool.rec.{((0) + 1)} (fun (x1 : @Bool) => (Sort 0)) @True @False x0))

theorem true_ne_false : (@Not (@Eq.{((0) + 1)} @Bool @Bool.true @Bool.false)) :=
  (fun (x0 : (@Eq.{((0) + 1)} @Bool @Bool.true @Bool.false)) => (@eq_subst.{((0) + 1)} @Bool @bool_is_true @Bool.true @Bool.false x0 @True.intro))

def bool_neg : (∀ (x0 : @Bool), @Bool) :=
  (fun (x0 : @Bool) => (@Bool.rec.{((0) + 1)} (fun (x1 : @Bool) => @Bool) @Bool.false @Bool.true x0))

theorem bool_ne_neg_self : (∀ (x0 : @Bool), (@Not (@Eq.{((0) + 1)} @Bool x0 (@bool_neg x0)))) :=
  (fun (x0 : @Bool) => (@Bool.rec.{0} (fun (x1 : @Bool) => (@Not (@Eq.{((0) + 1)} @Bool x1 (@bool_neg x1)))) @true_ne_false (fun (x1 : (@Eq.{((0) + 1)} @Bool @Bool.false @Bool.true)) => (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x1))) x0))

end
end DaoliKernelV2Export

end WenCone.bool_ne_neg_self

namespace WenCone.cover_glued_global_section
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

theorem eq_subst.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x2 x3)), (∀ (x5 : (x1 x2)), (x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (∀ (x1 : x0), (Sort 0))) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x2 x3)) => (fun (x5 : (x1 x2)) => (@Eq.rec.{0, u0} x0 x2 (fun (x6 : x0) => (fun (x7 : (@Eq.{u0} x0 x2 x6)) => (x1 x6))) x5 x3 x4)))))))

theorem eq_symm.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : (@Eq.{u0} x0 x1 x2)), (@Eq.{u0} x0 x2 x1))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : (@Eq.{u0} x0 x1 x2)) => (@eq_subst.{u0} x0 (fun (x4 : x0) => (@Eq.{u0} x0 x4 x1)) x1 x2 x3 (@Eq.refl.{u0} x0 x1))))))

inductive Bool : (Sort ((0) + 1)) where
  | true : @Bool
  | false : @Bool

inductive And : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | intro : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (∀ (x3 : x1), (@And x0 x1)))))

inductive Prod.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (Sort (((max u0 u1)) + 1)))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : x0), (∀ (x3 : x1), (@Prod x0 x1)))))

def prod_fst.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (@Prod.{u0, u1} x0 x1)), x0))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (@Prod.{u0, u1} x0 x1)) => (@Prod.rec.{((u0) + 1), u0, u1} x0 x1 (fun (x3 : (@Prod.{u0, u1} x0 x1)) => x0) (fun (x3 : x0) => (fun (x4 : x1) => x3)) x2))))

def prod_snd.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (@Prod.{u0, u1} x0 x1)), x1))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (@Prod.{u0, u1} x0 x1)) => (@Prod.rec.{((u1) + 1), u0, u1} x0 x1 (fun (x3 : (@Prod.{u0, u1} x0 x1)) => x1) (fun (x3 : x0) => (fun (x4 : x1) => x4)) x2))))

inductive Exists.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (Sort 0))) where
  | intro : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : (x1 x2)), (@Exists x0 x1)))))

inductive CoverSite : (Sort ((0) + 1)) where
  | cover_site_a : @CoverSite
  | cover_site_b : @CoverSite
  | cover_site_c : @CoverSite

def cover_next : (∀ (x0 : @CoverSite), @CoverSite) :=
  (fun (x0 : @CoverSite) => (@CoverSite.rec.{((0) + 1)} (fun (x1 : @CoverSite) => @CoverSite) @CoverSite.cover_site_b @CoverSite.cover_site_c @CoverSite.cover_site_a x0))

def ChartsAgree : (∀ (x0 : (∀ (x0 : @CoverSite), (@Prod.{0, 0} @Bool @Bool))), (Sort 0)) :=
  (fun (x0 : (∀ (x0 : @CoverSite), (@Prod.{0, 0} @Bool @Bool))) => (∀ (x1 : @CoverSite), (@Eq.{((0) + 1)} @Bool (@prod_snd.{0, 0} @Bool @Bool (x0 x1)) (@prod_fst.{0, 0} @Bool @Bool (x0 (@cover_next x1))))))

def GluesCharts : (∀ (x0 : (∀ (x0 : @CoverSite), (@Prod.{0, 0} @Bool @Bool))), (∀ (x1 : (∀ (x1 : @CoverSite), @Bool)), (Sort 0))) :=
  (fun (x0 : (∀ (x0 : @CoverSite), (@Prod.{0, 0} @Bool @Bool))) => (fun (x1 : (∀ (x1 : @CoverSite), @Bool)) => (∀ (x2 : @CoverSite), (@And (@Eq.{((0) + 1)} @Bool (x1 x2) (@prod_fst.{0, 0} @Bool @Bool (x0 x2))) (@Eq.{((0) + 1)} @Bool (x1 (@cover_next x2)) (@prod_snd.{0, 0} @Bool @Bool (x0 x2)))))))

theorem cover_glued_global_section : (∀ (x0 : (∀ (x0 : @CoverSite), (@Prod.{0, 0} @Bool @Bool))), (∀ (x1 : (@ChartsAgree x0)), (@Exists.{((0) + 1)} (∀ (x2 : @CoverSite), @Bool) (fun (x2 : (∀ (x2 : @CoverSite), @Bool)) => (@GluesCharts x0 x2))))) :=
  (fun (x0 : (∀ (x0 : @CoverSite), (@Prod.{0, 0} @Bool @Bool))) => (fun (x1 : (@ChartsAgree x0)) => (@Exists.intro.{((0) + 1)} (∀ (x2 : @CoverSite), @Bool) (fun (x2 : (∀ (x2 : @CoverSite), @Bool)) => (@GluesCharts x0 x2)) (fun (x2 : @CoverSite) => (@prod_fst.{0, 0} @Bool @Bool (x0 x2))) (fun (x2 : @CoverSite) => (@And.intro (@Eq.{((0) + 1)} @Bool (@prod_fst.{0, 0} @Bool @Bool (x0 x2)) (@prod_fst.{0, 0} @Bool @Bool (x0 x2))) (@Eq.{((0) + 1)} @Bool (@prod_fst.{0, 0} @Bool @Bool (x0 (@cover_next x2))) (@prod_snd.{0, 0} @Bool @Bool (x0 x2))) (@Eq.refl.{((0) + 1)} @Bool (@prod_fst.{0, 0} @Bool @Bool (x0 x2))) (@eq_symm.{((0) + 1)} @Bool (@prod_snd.{0, 0} @Bool @Bool (x0 x2)) (@prod_fst.{0, 0} @Bool @Bool (x0 (@cover_next x2))) (x1 x2)))))))

end
end DaoliKernelV2Export

end WenCone.cover_glued_global_section

namespace WenCone.cover_section_fixes_holonomy
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

theorem eq_subst.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x2 x3)), (∀ (x5 : (x1 x2)), (x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (∀ (x1 : x0), (Sort 0))) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x2 x3)) => (fun (x5 : (x1 x2)) => (@Eq.rec.{0, u0} x0 x2 (fun (x6 : x0) => (fun (x7 : (@Eq.{u0} x0 x2 x6)) => (x1 x6))) x5 x3 x4)))))))

theorem eq_trans.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x1 x2)), (∀ (x5 : (@Eq.{u0} x0 x2 x3)), (@Eq.{u0} x0 x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x1 x2)) => (fun (x5 : (@Eq.{u0} x0 x2 x3)) => (@eq_subst.{u0} x0 (fun (x6 : x0) => (@Eq.{u0} x0 x1 x6)) x2 x3 x5 x4)))))))

theorem eq_congr_arg.{u0, u1} : (∀ (x0 : (Sort u0)), (∀ (x1 : (Sort u1)), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : (@Eq.{u0} x0 x3 x4)), (@Eq.{u1} x1 (x2 x3) (x2 x4)))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (Sort u1)) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : (@Eq.{u0} x0 x3 x4)) => (@eq_subst.{u0} x0 (fun (x6 : x0) => (@Eq.{u1} x1 (x2 x3) (x2 x6))) x3 x4 x5 (@Eq.refl.{u1} x1 (x2 x3)))))))))

inductive Bool : (Sort ((0) + 1)) where
  | true : @Bool
  | false : @Bool

def bool_neg : (∀ (x0 : @Bool), @Bool) :=
  (fun (x0 : @Bool) => (@Bool.rec.{((0) + 1)} (fun (x1 : @Bool) => @Bool) @Bool.false @Bool.true x0))

inductive CoverSite : (Sort ((0) + 1)) where
  | cover_site_a : @CoverSite
  | cover_site_b : @CoverSite
  | cover_site_c : @CoverSite

def cover_next : (∀ (x0 : @CoverSite), @CoverSite) :=
  (fun (x0 : @CoverSite) => (@CoverSite.rec.{((0) + 1)} (fun (x1 : @CoverSite) => @CoverSite) @CoverSite.cover_site_b @CoverSite.cover_site_c @CoverSite.cover_site_a x0))

def cover_transport : (∀ (x0 : @Bool), (∀ (x1 : @Bool), @Bool)) :=
  (fun (x0 : @Bool) => (fun (x1 : @Bool) => (@Bool.rec.{((0) + 1)} (fun (x2 : @Bool) => @Bool) (@bool_neg x1) x1 x0)))

def GlobalSection : (∀ (x0 : (∀ (x0 : @CoverSite), @Bool)), (∀ (x1 : (∀ (x1 : @CoverSite), @Bool)), (Sort 0))) :=
  (fun (x0 : (∀ (x0 : @CoverSite), @Bool)) => (fun (x1 : (∀ (x1 : @CoverSite), @Bool)) => (∀ (x2 : @CoverSite), (@Eq.{((0) + 1)} @Bool (x1 (@cover_next x2)) (@cover_transport (x0 x2) (x1 x2))))))

def cover_holonomy : (∀ (x0 : (∀ (x0 : @CoverSite), @Bool)), (∀ (x1 : @Bool), @Bool)) :=
  (fun (x0 : (∀ (x0 : @CoverSite), @Bool)) => (fun (x1 : @Bool) => (@cover_transport (x0 @CoverSite.cover_site_c) (@cover_transport (x0 @CoverSite.cover_site_b) (@cover_transport (x0 @CoverSite.cover_site_a) x1)))))

theorem cover_section_fixes_holonomy : (∀ (x0 : (∀ (x0 : @CoverSite), @Bool)), (∀ (x1 : (∀ (x1 : @CoverSite), @Bool)), (∀ (x2 : (@GlobalSection x0 x1)), (@Eq.{((0) + 1)} @Bool (x1 @CoverSite.cover_site_a) (@cover_holonomy x0 (x1 @CoverSite.cover_site_a)))))) :=
  (fun (x0 : (∀ (x0 : @CoverSite), @Bool)) => (fun (x1 : (∀ (x1 : @CoverSite), @Bool)) => (fun (x2 : (@GlobalSection x0 x1)) => (@eq_trans.{((0) + 1)} @Bool (x1 @CoverSite.cover_site_a) (@cover_transport (x0 @CoverSite.cover_site_c) (x1 @CoverSite.cover_site_c)) (@cover_holonomy x0 (x1 @CoverSite.cover_site_a)) (x2 @CoverSite.cover_site_c) (@eq_trans.{((0) + 1)} @Bool (@cover_transport (x0 @CoverSite.cover_site_c) (x1 @CoverSite.cover_site_c)) (@cover_transport (x0 @CoverSite.cover_site_c) (@cover_transport (x0 @CoverSite.cover_site_b) (x1 @CoverSite.cover_site_b))) (@cover_holonomy x0 (x1 @CoverSite.cover_site_a)) (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Bool @Bool (@cover_transport (x0 @CoverSite.cover_site_c)) (x1 @CoverSite.cover_site_c) (@cover_transport (x0 @CoverSite.cover_site_b) (x1 @CoverSite.cover_site_b)) (x2 @CoverSite.cover_site_b)) (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Bool @Bool (fun (x3 : @Bool) => (@cover_transport (x0 @CoverSite.cover_site_c) (@cover_transport (x0 @CoverSite.cover_site_b) x3))) (x1 @CoverSite.cover_site_b) (@cover_transport (x0 @CoverSite.cover_site_a) (x1 @CoverSite.cover_site_a)) (x2 @CoverSite.cover_site_a)))))))

end
end DaoliKernelV2Export

end WenCone.cover_section_fixes_holonomy

namespace WenCone.cover_mobius_holonomy_refutes_global
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def Not : (∀ (x0 : (Sort 0)), (Sort 0)) :=
  (fun (x0 : (Sort 0)) => (∀ (x1 : x0), @False))

inductive True : (Sort 0) where
  | intro : @True

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

theorem eq_subst.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x2 x3)), (∀ (x5 : (x1 x2)), (x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (∀ (x1 : x0), (Sort 0))) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x2 x3)) => (fun (x5 : (x1 x2)) => (@Eq.rec.{0, u0} x0 x2 (fun (x6 : x0) => (fun (x7 : (@Eq.{u0} x0 x2 x6)) => (x1 x6))) x5 x3 x4)))))))

theorem eq_symm.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : (@Eq.{u0} x0 x1 x2)), (@Eq.{u0} x0 x2 x1))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : (@Eq.{u0} x0 x1 x2)) => (@eq_subst.{u0} x0 (fun (x4 : x0) => (@Eq.{u0} x0 x4 x1)) x1 x2 x3 (@Eq.refl.{u0} x0 x1))))))

theorem eq_trans.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x1 x2)), (∀ (x5 : (@Eq.{u0} x0 x2 x3)), (@Eq.{u0} x0 x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x1 x2)) => (fun (x5 : (@Eq.{u0} x0 x2 x3)) => (@eq_subst.{u0} x0 (fun (x6 : x0) => (@Eq.{u0} x0 x1 x6)) x2 x3 x5 x4)))))))

theorem eq_congr_arg.{u0, u1} : (∀ (x0 : (Sort u0)), (∀ (x1 : (Sort u1)), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : (@Eq.{u0} x0 x3 x4)), (@Eq.{u1} x1 (x2 x3) (x2 x4)))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (Sort u1)) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : (@Eq.{u0} x0 x3 x4)) => (@eq_subst.{u0} x0 (fun (x6 : x0) => (@Eq.{u1} x1 (x2 x3) (x2 x6))) x3 x4 x5 (@Eq.refl.{u1} x1 (x2 x3)))))))))

inductive Bool : (Sort ((0) + 1)) where
  | true : @Bool
  | false : @Bool

def bool_is_true : (∀ (x0 : @Bool), (Sort 0)) :=
  (fun (x0 : @Bool) => (@Bool.rec.{((0) + 1)} (fun (x1 : @Bool) => (Sort 0)) @True @False x0))

theorem true_ne_false : (@Not (@Eq.{((0) + 1)} @Bool @Bool.true @Bool.false)) :=
  (fun (x0 : (@Eq.{((0) + 1)} @Bool @Bool.true @Bool.false)) => (@eq_subst.{((0) + 1)} @Bool @bool_is_true @Bool.true @Bool.false x0 @True.intro))

def bool_neg : (∀ (x0 : @Bool), @Bool) :=
  (fun (x0 : @Bool) => (@Bool.rec.{((0) + 1)} (fun (x1 : @Bool) => @Bool) @Bool.false @Bool.true x0))

inductive Exists.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (Sort 0))) where
  | intro : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : (x1 x2)), (@Exists x0 x1)))))

inductive CoverSite : (Sort ((0) + 1)) where
  | cover_site_a : @CoverSite
  | cover_site_b : @CoverSite
  | cover_site_c : @CoverSite

def cover_next : (∀ (x0 : @CoverSite), @CoverSite) :=
  (fun (x0 : @CoverSite) => (@CoverSite.rec.{((0) + 1)} (fun (x1 : @CoverSite) => @CoverSite) @CoverSite.cover_site_b @CoverSite.cover_site_c @CoverSite.cover_site_a x0))

def cover_transport : (∀ (x0 : @Bool), (∀ (x1 : @Bool), @Bool)) :=
  (fun (x0 : @Bool) => (fun (x1 : @Bool) => (@Bool.rec.{((0) + 1)} (fun (x2 : @Bool) => @Bool) (@bool_neg x1) x1 x0)))

def GlobalSection : (∀ (x0 : (∀ (x0 : @CoverSite), @Bool)), (∀ (x1 : (∀ (x1 : @CoverSite), @Bool)), (Sort 0))) :=
  (fun (x0 : (∀ (x0 : @CoverSite), @Bool)) => (fun (x1 : (∀ (x1 : @CoverSite), @Bool)) => (∀ (x2 : @CoverSite), (@Eq.{((0) + 1)} @Bool (x1 (@cover_next x2)) (@cover_transport (x0 x2) (x1 x2))))))

def cover_holonomy : (∀ (x0 : (∀ (x0 : @CoverSite), @Bool)), (∀ (x1 : @Bool), @Bool)) :=
  (fun (x0 : (∀ (x0 : @CoverSite), @Bool)) => (fun (x1 : @Bool) => (@cover_transport (x0 @CoverSite.cover_site_c) (@cover_transport (x0 @CoverSite.cover_site_b) (@cover_transport (x0 @CoverSite.cover_site_a) x1)))))

def mobius_twist : (∀ (x0 : @CoverSite), @Bool) :=
  (fun (x0 : @CoverSite) => (@CoverSite.rec.{((0) + 1)} (fun (x1 : @CoverSite) => @Bool) @Bool.false @Bool.false @Bool.true x0))

theorem bool_ne_neg_self : (∀ (x0 : @Bool), (@Not (@Eq.{((0) + 1)} @Bool x0 (@bool_neg x0)))) :=
  (fun (x0 : @Bool) => (@Bool.rec.{0} (fun (x1 : @Bool) => (@Not (@Eq.{((0) + 1)} @Bool x1 (@bool_neg x1)))) @true_ne_false (fun (x1 : (@Eq.{((0) + 1)} @Bool @Bool.false @Bool.true)) => (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x1))) x0))

theorem cover_section_fixes_holonomy : (∀ (x0 : (∀ (x0 : @CoverSite), @Bool)), (∀ (x1 : (∀ (x1 : @CoverSite), @Bool)), (∀ (x2 : (@GlobalSection x0 x1)), (@Eq.{((0) + 1)} @Bool (x1 @CoverSite.cover_site_a) (@cover_holonomy x0 (x1 @CoverSite.cover_site_a)))))) :=
  (fun (x0 : (∀ (x0 : @CoverSite), @Bool)) => (fun (x1 : (∀ (x1 : @CoverSite), @Bool)) => (fun (x2 : (@GlobalSection x0 x1)) => (@eq_trans.{((0) + 1)} @Bool (x1 @CoverSite.cover_site_a) (@cover_transport (x0 @CoverSite.cover_site_c) (x1 @CoverSite.cover_site_c)) (@cover_holonomy x0 (x1 @CoverSite.cover_site_a)) (x2 @CoverSite.cover_site_c) (@eq_trans.{((0) + 1)} @Bool (@cover_transport (x0 @CoverSite.cover_site_c) (x1 @CoverSite.cover_site_c)) (@cover_transport (x0 @CoverSite.cover_site_c) (@cover_transport (x0 @CoverSite.cover_site_b) (x1 @CoverSite.cover_site_b))) (@cover_holonomy x0 (x1 @CoverSite.cover_site_a)) (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Bool @Bool (@cover_transport (x0 @CoverSite.cover_site_c)) (x1 @CoverSite.cover_site_c) (@cover_transport (x0 @CoverSite.cover_site_b) (x1 @CoverSite.cover_site_b)) (x2 @CoverSite.cover_site_b)) (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Bool @Bool (fun (x3 : @Bool) => (@cover_transport (x0 @CoverSite.cover_site_c) (@cover_transport (x0 @CoverSite.cover_site_b) x3))) (x1 @CoverSite.cover_site_b) (@cover_transport (x0 @CoverSite.cover_site_a) (x1 @CoverSite.cover_site_a)) (x2 @CoverSite.cover_site_a)))))))

theorem cover_mobius_holonomy_refutes_global : (@Not (@Exists.{((0) + 1)} (∀ (x0 : @CoverSite), @Bool) (fun (x0 : (∀ (x0 : @CoverSite), @Bool)) => (@GlobalSection @mobius_twist x0)))) :=
  (fun (x0 : (@Exists.{((0) + 1)} (∀ (x0 : @CoverSite), @Bool) (fun (x0 : (∀ (x0 : @CoverSite), @Bool)) => (@GlobalSection @mobius_twist x0)))) => (@Exists.rec.{((0) + 1)} (∀ (x1 : @CoverSite), @Bool) (fun (x1 : (∀ (x1 : @CoverSite), @Bool)) => (@GlobalSection @mobius_twist x1)) (fun (x1 : (@Exists.{((0) + 1)} (∀ (x1 : @CoverSite), @Bool) (fun (x1 : (∀ (x1 : @CoverSite), @Bool)) => (@GlobalSection @mobius_twist x1)))) => @False) (fun (x1 : (∀ (x1 : @CoverSite), @Bool)) => (fun (x2 : ((fun (x2 : (∀ (x2 : @CoverSite), @Bool)) => (@GlobalSection @mobius_twist x2)) x1)) => (@bool_ne_neg_self (x1 @CoverSite.cover_site_a) (@cover_section_fixes_holonomy @mobius_twist x1 x2)))) x0))

end
end DaoliKernelV2Export

end WenCone.cover_mobius_holonomy_refutes_global

namespace WenCone.lawvere_gap_unsaid
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def Not : (∀ (x0 : (Sort 0)), (Sort 0)) :=
  (fun (x0 : (Sort 0)) => (∀ (x1 : x0), @False))

inductive Exists.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (Sort 0))) where
  | intro : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : (x1 x2)), (@Exists x0 x1)))))

def diag_gap.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (∀ (x2 : x1), x1)), (∀ (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x1))), (∀ (x4 : x0), x1))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (∀ (x2 : x1), x1)) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x1))) => (fun (x4 : x0) => (x2 (x3 x4 x4)))))))

theorem lawvere_gap_unsaid.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (∀ (x2 : x1), (∀ (x3 : x1), (Sort 0)))), (∀ (x3 : (∀ (x3 : x1), x1)), (∀ (x4 : (∀ (x4 : x1), (@Not (x2 x4 (x3 x4))))), (∀ (x5 : (∀ (x5 : x0), (∀ (x6 : x0), x1))), (@Not (@Exists.{((u0) + 1)} x0 (fun (x6 : x0) => (∀ (x7 : x0), (x2 (x5 x6 x7) (@diag_gap.{u0, u1} x0 x1 x3 x5 x7)))))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (∀ (x2 : x1), (∀ (x3 : x1), (Sort 0)))) => (fun (x3 : (∀ (x3 : x1), x1)) => (fun (x4 : (∀ (x4 : x1), (@Not (x2 x4 (x3 x4))))) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x0), x1))) => (fun (x6 : (@Exists.{((u0) + 1)} x0 (fun (x6 : x0) => (∀ (x7 : x0), (x2 (x5 x6 x7) (@diag_gap.{u0, u1} x0 x1 x3 x5 x7)))))) => (@Exists.rec.{((u0) + 1)} x0 (fun (x7 : x0) => (∀ (x8 : x0), (x2 (x5 x7 x8) (@diag_gap.{u0, u1} x0 x1 x3 x5 x8)))) (fun (x7 : (@Exists.{((u0) + 1)} x0 (fun (x7 : x0) => (∀ (x8 : x0), (x2 (x5 x7 x8) (@diag_gap.{u0, u1} x0 x1 x3 x5 x8)))))) => @False) (fun (x7 : x0) => (fun (x8 : ((fun (x8 : x0) => (∀ (x9 : x0), (x2 (x5 x8 x9) (@diag_gap.{u0, u1} x0 x1 x3 x5 x9)))) x7)) => (x4 (x5 x7 x7) (x8 x7)))) x6))))))))

end
end DaoliKernelV2Export

end WenCone.lawvere_gap_unsaid

namespace WenCone.wall4_stratified_quote_witness
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def Not : (∀ (x0 : (Sort 0)), (Sort 0)) :=
  (fun (x0 : (Sort 0)) => (∀ (x1 : x0), @False))

inductive True : (Sort 0) where
  | intro : @True

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

theorem eq_subst.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x2 x3)), (∀ (x5 : (x1 x2)), (x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (∀ (x1 : x0), (Sort 0))) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x2 x3)) => (fun (x5 : (x1 x2)) => (@Eq.rec.{0, u0} x0 x2 (fun (x6 : x0) => (fun (x7 : (@Eq.{u0} x0 x2 x6)) => (x1 x6))) x5 x3 x4)))))))

theorem eq_symm.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : (@Eq.{u0} x0 x1 x2)), (@Eq.{u0} x0 x2 x1))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : (@Eq.{u0} x0 x1 x2)) => (@eq_subst.{u0} x0 (fun (x4 : x0) => (@Eq.{u0} x0 x4 x1)) x1 x2 x3 (@Eq.refl.{u0} x0 x1))))))

theorem eq_trans.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x1 x2)), (∀ (x5 : (@Eq.{u0} x0 x2 x3)), (@Eq.{u0} x0 x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x1 x2)) => (fun (x5 : (@Eq.{u0} x0 x2 x3)) => (@eq_subst.{u0} x0 (fun (x6 : x0) => (@Eq.{u0} x0 x1 x6)) x2 x3 x5 x4)))))))

theorem eq_congr_arg.{u0, u1} : (∀ (x0 : (Sort u0)), (∀ (x1 : (Sort u1)), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : (@Eq.{u0} x0 x3 x4)), (@Eq.{u1} x1 (x2 x3) (x2 x4)))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (Sort u1)) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : (@Eq.{u0} x0 x3 x4)) => (@eq_subst.{u0} x0 (fun (x6 : x0) => (@Eq.{u1} x1 (x2 x3) (x2 x6))) x3 x4 x5 (@Eq.refl.{u1} x1 (x2 x3)))))))))

inductive And : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | intro : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (∀ (x3 : x1), (@And x0 x1)))))

inductive Exists.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (Sort 0))) where
  | intro : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : (x1 x2)), (@Exists x0 x1)))))

inductive Nat : (Sort ((0) + 1)) where
  | zero : @Nat
  | succ : (∀ (x0 : @Nat), @Nat)

def add : (∀ (x0 : @Nat), (∀ (x1 : @Nat), @Nat)) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (@Nat.rec.{((0) + 1)} (fun (x2 : @Nat) => @Nat) x1 (fun (x2 : @Nat) => (fun (x3 : @Nat) => (@Nat.succ x3))) x0)))

def nat_is_succ : (∀ (x0 : @Nat), (Sort 0)) :=
  (fun (x0 : @Nat) => (@Nat.rec.{((0) + 1)} (fun (x1 : @Nat) => (Sort 0)) @False (fun (x1 : @Nat) => (fun (x2 : (Sort 0)) => @True)) x0))

theorem succ_ne_zero : (∀ (x0 : @Nat), (@Not (@Eq.{((0) + 1)} @Nat (@Nat.succ x0) @Nat.zero))) :=
  (fun (x0 : @Nat) => (fun (x1 : (@Eq.{((0) + 1)} @Nat (@Nat.succ x0) @Nat.zero)) => (@eq_subst.{((0) + 1)} @Nat @nat_is_succ (@Nat.succ x0) @Nat.zero x1 @True.intro)))

def nat_pred : (∀ (x0 : @Nat), @Nat) :=
  (fun (x0 : @Nat) => (@Nat.rec.{((0) + 1)} (fun (x1 : @Nat) => @Nat) @Nat.zero (fun (x1 : @Nat) => (fun (x2 : @Nat) => x1)) x0))

theorem succ_inj : (∀ (x0 : @Nat), (∀ (x1 : @Nat), (∀ (x2 : (@Eq.{((0) + 1)} @Nat (@Nat.succ x0) (@Nat.succ x1))), (@Eq.{((0) + 1)} @Nat x0 x1)))) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (fun (x2 : (@Eq.{((0) + 1)} @Nat (@Nat.succ x0) (@Nat.succ x1))) => (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Nat @Nat @nat_pred (@Nat.succ x0) (@Nat.succ x1) x2))))

theorem add_zero_right : (∀ (x0 : @Nat), (@Eq.{((0) + 1)} @Nat (@add x0 @Nat.zero) x0)) :=
  (fun (x0 : @Nat) => (@Nat.rec.{0} (fun (x1 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x1 @Nat.zero) x1)) (@Eq.refl.{((0) + 1)} @Nat @Nat.zero) (fun (x1 : @Nat) => (fun (x2 : (@Eq.{((0) + 1)} @Nat (@add x1 @Nat.zero) x1)) => (@eq_congr_arg.{((0) + 1), ((0) + 1)} @Nat @Nat @Nat.succ (@add x1 @Nat.zero) x1 x2))) x0))

def DLe : (∀ (x0 : @Nat), (∀ (x1 : @Nat), (Sort 0))) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (@Exists.{((0) + 1)} @Nat (fun (x2 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x0 x2) x1)))))

theorem le_refl : (∀ (x0 : @Nat), (@DLe x0 x0)) :=
  (fun (x0 : @Nat) => (@Exists.intro.{((0) + 1)} @Nat (fun (x1 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x0 x1) x0)) @Nat.zero (@add_zero_right x0)))

theorem not_succ_le_zero : (∀ (x0 : @Nat), (@Not (@DLe (@Nat.succ x0) @Nat.zero))) :=
  (fun (x0 : @Nat) => (fun (x1 : (@DLe (@Nat.succ x0) @Nat.zero)) => (@Exists.rec.{((0) + 1)} @Nat (fun (x2 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add (@Nat.succ x0) x2) @Nat.zero)) (fun (x2 : (@DLe (@Nat.succ x0) @Nat.zero)) => @False) (fun (x2 : @Nat) => (fun (x3 : ((fun (x3 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add (@Nat.succ x0) x3) @Nat.zero)) x2)) => (@succ_ne_zero (@add x0 x2) x3))) x1)))

theorem le_of_succ_le_succ : (∀ (x0 : @Nat), (∀ (x1 : @Nat), (∀ (x2 : (@DLe (@Nat.succ x0) (@Nat.succ x1))), (@DLe x0 x1)))) :=
  (fun (x0 : @Nat) => (fun (x1 : @Nat) => (fun (x2 : (@DLe (@Nat.succ x0) (@Nat.succ x1))) => (@Exists.rec.{((0) + 1)} @Nat (fun (x3 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add (@Nat.succ x0) x3) (@Nat.succ x1))) (fun (x3 : (@DLe (@Nat.succ x0) (@Nat.succ x1))) => (@DLe x0 x1)) (fun (x3 : @Nat) => (fun (x4 : ((fun (x4 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add (@Nat.succ x0) x4) (@Nat.succ x1))) x3)) => (@Exists.intro.{((0) + 1)} @Nat (fun (x5 : @Nat) => (@Eq.{((0) + 1)} @Nat (@add x0 x5) x1)) x3 (@succ_inj (@add x0 x3) x1 x4)))) x2))))

theorem not_succ_le_self : (∀ (x0 : @Nat), (@Not (@DLe (@Nat.succ x0) x0))) :=
  (fun (x0 : @Nat) => (@Nat.rec.{0} (fun (x1 : @Nat) => (@Not (@DLe (@Nat.succ x1) x1))) (@not_succ_le_zero @Nat.zero) (fun (x1 : @Nat) => (fun (x2 : (@Not (@DLe (@Nat.succ x1) x1))) => (fun (x3 : (@DLe (@Nat.succ (@Nat.succ x1)) (@Nat.succ x1))) => (x2 (@le_of_succ_le_succ (@Nat.succ x1) x1 x3))))) x0))

def diag_gap.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (∀ (x2 : x1), x1)), (∀ (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x1))), (∀ (x4 : x0), x1))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (∀ (x2 : x1), x1)) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x1))) => (fun (x4 : x0) => (x2 (x3 x4 x4)))))))

theorem lawvere_gap_unsaid.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (∀ (x2 : x1), (∀ (x3 : x1), (Sort 0)))), (∀ (x3 : (∀ (x3 : x1), x1)), (∀ (x4 : (∀ (x4 : x1), (@Not (x2 x4 (x3 x4))))), (∀ (x5 : (∀ (x5 : x0), (∀ (x6 : x0), x1))), (@Not (@Exists.{((u0) + 1)} x0 (fun (x6 : x0) => (∀ (x7 : x0), (x2 (x5 x6 x7) (@diag_gap.{u0, u1} x0 x1 x3 x5 x7)))))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (∀ (x2 : x1), (∀ (x3 : x1), (Sort 0)))) => (fun (x3 : (∀ (x3 : x1), x1)) => (fun (x4 : (∀ (x4 : x1), (@Not (x2 x4 (x3 x4))))) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x0), x1))) => (fun (x6 : (@Exists.{((u0) + 1)} x0 (fun (x6 : x0) => (∀ (x7 : x0), (x2 (x5 x6 x7) (@diag_gap.{u0, u1} x0 x1 x3 x5 x7)))))) => (@Exists.rec.{((u0) + 1)} x0 (fun (x7 : x0) => (∀ (x8 : x0), (x2 (x5 x7 x8) (@diag_gap.{u0, u1} x0 x1 x3 x5 x8)))) (fun (x7 : (@Exists.{((u0) + 1)} x0 (fun (x7 : x0) => (∀ (x8 : x0), (x2 (x5 x7 x8) (@diag_gap.{u0, u1} x0 x1 x3 x5 x8)))))) => @False) (fun (x7 : x0) => (fun (x8 : ((fun (x8 : x0) => (∀ (x9 : x0), (x2 (x5 x8 x9) (@diag_gap.{u0, u1} x0 x1 x3 x5 x9)))) x7)) => (x4 (x5 x7 x7) (x8 x7)))) x6))))))))

theorem wall4_stratified_quote_witness.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (∀ (x2 : x1), (∀ (x3 : x1), (Sort 0)))), (∀ (x3 : (∀ (x3 : x1), x1)), (∀ (x4 : (∀ (x4 : x1), (@Not (x2 x4 (x3 x4))))), (∀ (x5 : (∀ (x5 : x0), (∀ (x6 : x0), x1))), (∀ (x6 : (∀ (x6 : x0), @Nat)), (∀ (x7 : (∀ (x7 : x0), x0)), (∀ (x8 : (∀ (x8 : x0), (@Eq.{((0) + 1)} @Nat (x6 (x7 x8)) (@Nat.succ (x6 x8))))), (@And (@Not (@Exists.{((u0) + 1)} x0 (fun (x9 : x0) => (∀ (x10 : x0), (x2 (x5 x9 x10) (@diag_gap.{u0, u1} x0 x1 x3 x5 x10)))))) (∀ (x9 : x0), (@Not (@Eq.{((u0) + 1)} x0 (x7 x9) x9))))))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (∀ (x2 : x1), (∀ (x3 : x1), (Sort 0)))) => (fun (x3 : (∀ (x3 : x1), x1)) => (fun (x4 : (∀ (x4 : x1), (@Not (x2 x4 (x3 x4))))) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x0), x1))) => (fun (x6 : (∀ (x6 : x0), @Nat)) => (fun (x7 : (∀ (x7 : x0), x0)) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((0) + 1)} @Nat (x6 (x7 x8)) (@Nat.succ (x6 x8))))) => (@And.intro (@Not (@Exists.{((u0) + 1)} x0 (fun (x9 : x0) => (∀ (x10 : x0), (x2 (x5 x9 x10) (@diag_gap.{u0, u1} x0 x1 x3 x5 x10)))))) (∀ (x9 : x0), (@Not (@Eq.{((u0) + 1)} x0 (x7 x9) x9))) (@lawvere_gap_unsaid.{u0, u1} x0 x1 x2 x3 x4 x5) (fun (x9 : x0) => (fun (x10 : (@Eq.{((u0) + 1)} x0 (x7 x9) x9)) => (@not_succ_le_self (x6 x9) (@eq_subst.{((0) + 1)} @Nat (fun (x11 : @Nat) => (@DLe (@Nat.succ (x6 x9)) x11)) (@Nat.succ (x6 x9)) (x6 x9) (@eq_trans.{((0) + 1)} @Nat (@Nat.succ (x6 x9)) (x6 (x7 x9)) (x6 x9) (@eq_symm.{((0) + 1)} @Nat (x6 (x7 x9)) (@Nat.succ (x6 x9)) (x8 x9)) (@eq_congr_arg.{((u0) + 1), ((0) + 1)} x0 @Nat x6 (x7 x9) x9 x10)) (@le_refl (@Nat.succ (x6 x9)))))))))))))))))

end
end DaoliKernelV2Export

end WenCone.wall4_stratified_quote_witness

namespace WenCone.dx_equivariant
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

inductive DynamicXiang.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (Sort (((max u0 (max u1 u2))) + 1))))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (∀ (x3 : x0), x1)), (∀ (x4 : (∀ (x4 : x0), (∀ (x5 : x2), x0))), (∀ (x5 : (∀ (x5 : x1), (∀ (x6 : x2), x1))), (∀ (x6 : (∀ (x6 : x0), (∀ (x7 : x2), (@Eq.{((u1) + 1)} x1 (x3 (x4 x6 x7)) (x5 (x3 x6) x7))))), (@DynamicXiang x0 x1 x2))))))))

def dx_proj.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : x0), x1))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@DynamicXiang.rec.{(max ((u0) + 1) ((u1) + 1)), u0, u1, u2} x0 x1 x2 (fun (x4 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (∀ (x5 : x0), x1)) (fun (x4 : (∀ (x4 : x0), x1)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x1), (∀ (x7 : x2), x1))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x2), (@Eq.{((u1) + 1)} x1 (x4 (x5 x7 x8)) (x6 (x4 x7) x8))))) => x4)))) x3)))))

def dx_micro_next.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : x0), (∀ (x5 : x2), x0)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@DynamicXiang.rec.{(imax ((u0) + 1) (max ((u2) + 1) ((u0) + 1))), u0, u1, u2} x0 x1 x2 (fun (x4 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (∀ (x5 : x0), (∀ (x6 : x2), x0))) (fun (x4 : (∀ (x4 : x0), x1)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x1), (∀ (x7 : x2), x1))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x2), (@Eq.{((u1) + 1)} x1 (x4 (x5 x7 x8)) (x6 (x4 x7) x8))))) => x5)))) x3)))))

def dx_reduced.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : x1), (∀ (x5 : x2), x1)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@DynamicXiang.rec.{(imax ((u1) + 1) (max ((u2) + 1) ((u1) + 1))), u0, u1, u2} x0 x1 x2 (fun (x4 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (∀ (x5 : x1), (∀ (x6 : x2), x1))) (fun (x4 : (∀ (x4 : x0), x1)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x1), (∀ (x7 : x2), x1))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x2), (@Eq.{((u1) + 1)} x1 (x4 (x5 x7 x8)) (x6 (x4 x7) x8))))) => x6)))) x3)))))

theorem dx_equivariant.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : x0), (∀ (x5 : x2), (@Eq.{((u1) + 1)} x1 (@dx_proj.{u0, u1, u2} x0 x1 x2 x3 (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x3 x4 x5)) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x3 (@dx_proj.{u0, u1, u2} x0 x1 x2 x3 x4) x5)))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (fun (x4 : x0) => (fun (x5 : x2) => (@DynamicXiang.rec.{0, u0, u1, u2} x0 x1 x2 (fun (x6 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@Eq.{((u1) + 1)} x1 (@dx_proj.{u0, u1, u2} x0 x1 x2 x6 (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x6 x4 x5)) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x6 (@dx_proj.{u0, u1, u2} x0 x1 x2 x6 x4) x5))) (fun (x6 : (∀ (x6 : x0), x1)) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x2), x0))) => (fun (x8 : (∀ (x8 : x1), (∀ (x9 : x2), x1))) => (fun (x9 : (∀ (x9 : x0), (∀ (x10 : x2), (@Eq.{((u1) + 1)} x1 (x6 (x7 x9 x10)) (x8 (x6 x9) x10))))) => (x9 x4 x5))))) x3)))))))

end
end DaoliKernelV2Export

end WenCone.dx_equivariant

namespace WenCone.zi_coherence_to_yun_no_split
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def Not : (∀ (x0 : (Sort 0)), (Sort 0)) :=
  (fun (x0 : (Sort 0)) => (∀ (x1 : x0), @False))

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

theorem eq_subst.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x2 x3)), (∀ (x5 : (x1 x2)), (x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (∀ (x1 : x0), (Sort 0))) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x2 x3)) => (fun (x5 : (x1 x2)) => (@Eq.rec.{0, u0} x0 x2 (fun (x6 : x0) => (fun (x7 : (@Eq.{u0} x0 x2 x6)) => (x1 x6))) x5 x3 x4)))))))

theorem eq_symm.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : (@Eq.{u0} x0 x1 x2)), (@Eq.{u0} x0 x2 x1))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : (@Eq.{u0} x0 x1 x2)) => (@eq_subst.{u0} x0 (fun (x4 : x0) => (@Eq.{u0} x0 x4 x1)) x1 x2 x3 (@Eq.refl.{u0} x0 x1))))))

theorem eq_trans.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x1 x2)), (∀ (x5 : (@Eq.{u0} x0 x2 x3)), (@Eq.{u0} x0 x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x1 x2)) => (fun (x5 : (@Eq.{u0} x0 x2 x3)) => (@eq_subst.{u0} x0 (fun (x6 : x0) => (@Eq.{u0} x0 x1 x6)) x2 x3 x5 x4)))))))

theorem eq_congr_arg.{u0, u1} : (∀ (x0 : (Sort u0)), (∀ (x1 : (Sort u1)), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : (@Eq.{u0} x0 x3 x4)), (@Eq.{u1} x1 (x2 x3) (x2 x4)))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (Sort u1)) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : (@Eq.{u0} x0 x3 x4)) => (@eq_subst.{u0} x0 (fun (x6 : x0) => (@Eq.{u1} x1 (x2 x3) (x2 x6))) x3 x4 x5 (@Eq.refl.{u1} x1 (x2 x3)))))))))

inductive And : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | intro : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (∀ (x3 : x1), (@And x0 x1)))))

theorem and_left : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x0))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x0) (fun (x3 : x0) => (fun (x4 : x1) => x3)) x2))))

theorem and_right : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x1))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x1) (fun (x3 : x0) => (fun (x4 : x1) => x4)) x2))))

inductive Exists.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (Sort 0))) where
  | intro : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : (x1 x2)), (@Exists x0 x1)))))

inductive OrderedScale.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (Sort ((u0) + 1))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (∀ (x2 : x0), (∀ (x3 : x0), x0))), (∀ (x3 : (∀ (x3 : x0), (∀ (x4 : x0), (Sort 0)))), (∀ (x4 : x0), (∀ (x5 : (∀ (x5 : x0), (x3 x5 x5))), (∀ (x6 : (∀ (x6 : x0), (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : (x3 x6 x7)), (∀ (x10 : (x3 x7 x8)), (x3 x6 x8))))))), (∀ (x7 : (∀ (x7 : x0), (@Eq.{((u0) + 1)} x0 (x2 x1 x7) x7))), (∀ (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x2 x8 x1) x8))), (∀ (x9 : (∀ (x9 : x0), (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : (x3 x9 x10)), (∀ (x14 : (x3 x11 x12)), (x3 (x2 x9 x11) (x2 x10 x12))))))))), (@OrderedScale x0)))))))))))

def scale_add.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), x0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{((u0) + 1), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => (∀ (x3 : x0), (∀ (x4 : x0), x0))) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x3))))))))) x1)))

def scale_le.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{(imax ((u0) + 1) (max ((u0) + 1) ((0) + 1))), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => (∀ (x3 : x0), (∀ (x4 : x0), (Sort 0)))) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x4))))))))) x1)))

def Box.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : x0), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : x0) => (∀ (x4 : x0), (∀ (x5 : (x1 x3 x4)), (x2 x4)))))))

def Closed.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (∀ (x3 : x0), (∀ (x4 : (x2 x3)), (@Box.{u0} x0 x1 x2 x3))))))

inductive ScaleUnit.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (Sort (((max u0 (max u1 (max u2 u3)))) + 1)))))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (∀ (x4 : x0), x1)), (∀ (x5 : (∀ (x5 : x0), (∀ (x6 : x2), (∀ (x7 : x0), (Sort 0))))), (∀ (x6 : (@OrderedScale.{u3} x3)), (∀ (x7 : (∀ (x7 : x0), x3)), (∀ (x8 : (∀ (x8 : x0), (∀ (x9 : x2), x3))), (∀ (x9 : (∀ (x9 : x0), (∀ (x10 : x2), x3))), (∀ (x10 : x3), (∀ (x11 : (∀ (x11 : x0), (Sort 0))), (∀ (x12 : (∀ (x12 : x0), (∀ (x13 : (x11 x12)), (@scale_le.{u3} x3 x6 x10 (x7 x12))))), (∀ (x13 : (∀ (x13 : x0), (∀ (x14 : x2), (∀ (x15 : x0), (∀ (x16 : (x5 x13 x14 x15)), (@scale_le.{u3} x3 x6 (@scale_add.{u3} x3 x6 (x7 x15) (x9 x13 x14)) (@scale_add.{u3} x3 x6 (x7 x13) (x8 x13 x14)))))))), (@ScaleUnit x0 x1 x2 x3)))))))))))))))

def zi_horizon.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)), (∀ (x5 : x0), x1)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (Sort ((u3) + 1))) => (fun (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (@ScaleUnit.rec.{(max ((u0) + 1) ((u1) + 1)), u0, u1, u2, u3} x0 x1 x2 x3 (fun (x5 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (∀ (x6 : x0), x1)) (fun (x5 : (∀ (x5 : x0), x1)) => (fun (x6 : (∀ (x6 : x0), (∀ (x7 : x2), (∀ (x8 : x0), (Sort 0))))) => (fun (x7 : (@OrderedScale.{u3} x3)) => (fun (x8 : (∀ (x8 : x0), x3)) => (fun (x9 : (∀ (x9 : x0), (∀ (x10 : x2), x3))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x2), x3))) => (fun (x11 : x3) => (fun (x12 : (∀ (x12 : x0), (Sort 0))) => (fun (x13 : (∀ (x13 : x0), (∀ (x14 : (x12 x13)), (@scale_le.{u3} x3 x7 x11 (x8 x13))))) => (fun (x14 : (∀ (x14 : x0), (∀ (x15 : x2), (∀ (x16 : x0), (∀ (x17 : (x6 x14 x15 x16)), (@scale_le.{u3} x3 x7 (@scale_add.{u3} x3 x7 (x8 x16) (x10 x14 x15)) (@scale_add.{u3} x3 x7 (x8 x14) (x9 x14 x15)))))))) => x5)))))))))) x4))))))

def YunPreimage.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : x1), (∀ (x4 : x0), (Sort 0)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : x1) => (fun (x4 : x0) => (@Eq.{((u1) + 1)} x1 (x2 x4) x3))))))

def YunSplitAt.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (∀ (x4 : x1), (Sort 0)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : (∀ (x3 : x0), (Sort 0))) => (fun (x4 : x1) => (@And (@Exists.{((u0) + 1)} x0 (fun (x5 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x2 x4 x5) (x3 x5)))) (@Exists.{((u0) + 1)} x0 (fun (x5 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x2 x4 x5) (@Not (x3 x5)))))))))))

def StaticXiang.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : (∀ (x3 : x0), (Sort 0))) => (@Closed.{u0} x0 (fun (x4 : x0) => (fun (x5 : x0) => (@Eq.{((u1) + 1)} x1 (x2 x4) (x2 x5)))) x3)))))

inductive DynamicXiang.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (Sort (((max u0 (max u1 u2))) + 1))))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (∀ (x3 : x0), x1)), (∀ (x4 : (∀ (x4 : x0), (∀ (x5 : x2), x0))), (∀ (x5 : (∀ (x5 : x1), (∀ (x6 : x2), x1))), (∀ (x6 : (∀ (x6 : x0), (∀ (x7 : x2), (@Eq.{((u1) + 1)} x1 (x3 (x4 x6 x7)) (x5 (x3 x6) x7))))), (@DynamicXiang x0 x1 x2))))))))

def dx_proj.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : x0), x1))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@DynamicXiang.rec.{(max ((u0) + 1) ((u1) + 1)), u0, u1, u2} x0 x1 x2 (fun (x4 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (∀ (x5 : x0), x1)) (fun (x4 : (∀ (x4 : x0), x1)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x1), (∀ (x7 : x2), x1))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x2), (@Eq.{((u1) + 1)} x1 (x4 (x5 x7 x8)) (x6 (x4 x7) x8))))) => x4)))) x3)))))

def dx_micro_next.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : x0), (∀ (x5 : x2), x0)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@DynamicXiang.rec.{(imax ((u0) + 1) (max ((u2) + 1) ((u0) + 1))), u0, u1, u2} x0 x1 x2 (fun (x4 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (∀ (x5 : x0), (∀ (x6 : x2), x0))) (fun (x4 : (∀ (x4 : x0), x1)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x1), (∀ (x7 : x2), x1))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x2), (@Eq.{((u1) + 1)} x1 (x4 (x5 x7 x8)) (x6 (x4 x7) x8))))) => x5)))) x3)))))

def dx_reduced.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : x1), (∀ (x5 : x2), x1)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@DynamicXiang.rec.{(imax ((u1) + 1) (max ((u2) + 1) ((u1) + 1))), u0, u1, u2} x0 x1 x2 (fun (x4 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (∀ (x5 : x1), (∀ (x6 : x2), x1))) (fun (x4 : (∀ (x4 : x0), x1)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x1), (∀ (x7 : x2), x1))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x2), (@Eq.{((u1) + 1)} x1 (x4 (x5 x7 x8)) (x6 (x4 x7) x8))))) => x6)))) x3)))))

theorem dx_equivariant.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : x0), (∀ (x5 : x2), (@Eq.{((u1) + 1)} x1 (@dx_proj.{u0, u1, u2} x0 x1 x2 x3 (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x3 x4 x5)) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x3 (@dx_proj.{u0, u1, u2} x0 x1 x2 x3 x4) x5)))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (fun (x4 : x0) => (fun (x5 : x2) => (@DynamicXiang.rec.{0, u0, u1, u2} x0 x1 x2 (fun (x6 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@Eq.{((u1) + 1)} x1 (@dx_proj.{u0, u1, u2} x0 x1 x2 x6 (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x6 x4 x5)) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x6 (@dx_proj.{u0, u1, u2} x0 x1 x2 x6 x4) x5))) (fun (x6 : (∀ (x6 : x0), x1)) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x2), x0))) => (fun (x8 : (∀ (x8 : x1), (∀ (x9 : x2), x1))) => (fun (x9 : (∀ (x9 : x0), (∀ (x10 : x2), (@Eq.{((u1) + 1)} x1 (x6 (x7 x9 x10)) (x8 (x6 x9) x10))))) => (x9 x4 x5))))) x3)))))))

def ZiMacroCoherent.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)), (∀ (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))), (∀ (x6 : (∀ (x6 : x0), (Sort 0))), (Sort 0)))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (Sort ((u3) + 1))) => (fun (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x0), (Sort 0))) => (@And (@StaticXiang.{u0, u1} x0 x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4) x6) (@Exists.{(((max u0 (max u1 u2))) + 1)} (@DynamicXiang.{u0, u1, u2} x0 x1 x2) (fun (x7 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@And (@Eq.{(((max u0 u1)) + 1)} (∀ (x8 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x7) (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4)) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x8 : x0), (∀ (x9 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x7) x5))))))))))))

def YunTearFree.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)), (∀ (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))), (∀ (x6 : (∀ (x6 : x0), (Sort 0))), (Sort 0)))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (Sort ((u3) + 1))) => (fun (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x0), (Sort 0))) => (@And (∀ (x7 : x1), (@Not (@YunSplitAt.{u0, u1} x0 x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4) x6 x7))) (∀ (x7 : x1), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (@YunPreimage.{u0, u1} x0 x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4) x7 x8)), (∀ (x11 : (@YunPreimage.{u0, u1} x0 x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4) x7 x9)), (∀ (x12 : x2), (@YunPreimage.{u0, u1} x0 x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4) (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4 (x5 x8 x12)) (x5 x9 x12))))))))))))))))

theorem zi_coherence_to_yun_no_split.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)), (∀ (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))), (∀ (x6 : (∀ (x6 : x0), (Sort 0))), (∀ (x7 : (@ZiMacroCoherent.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6)), (@YunTearFree.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (Sort ((u3) + 1))) => (fun (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x0), (Sort 0))) => (fun (x7 : (@ZiMacroCoherent.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6)) => (let x8 : (∀ (x8 : x0), x1) := (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4); (@And.intro (∀ (x9 : x1), (@Not (@YunSplitAt.{u0, u1} x0 x1 x8 x6 x9))) (∀ (x9 : x1), (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : (@YunPreimage.{u0, u1} x0 x1 x8 x9 x10)), (∀ (x13 : (@YunPreimage.{u0, u1} x0 x1 x8 x9 x11)), (∀ (x14 : x2), (@YunPreimage.{u0, u1} x0 x1 x8 (x8 (x5 x10 x14)) (x5 x11 x14)))))))) (fun (x9 : x1) => (fun (x10 : (@YunSplitAt.{u0, u1} x0 x1 x8 x6 x9)) => (@Exists.rec.{((u0) + 1)} x0 (fun (x11 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x8 x9 x11) (@Not (x6 x11)))) (fun (x11 : (@Exists.{((u0) + 1)} x0 (fun (x11 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x8 x9 x11) (@Not (x6 x11)))))) => @False) (fun (x11 : x0) => (fun (x12 : ((fun (x12 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x8 x9 x12) (@Not (x6 x12)))) x11)) => (@Exists.rec.{((u0) + 1)} x0 (fun (x13 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x8 x9 x13) (x6 x13))) (fun (x13 : (@Exists.{((u0) + 1)} x0 (fun (x13 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x8 x9 x13) (x6 x13))))) => @False) (fun (x13 : x0) => (fun (x14 : ((fun (x14 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x8 x9 x14) (x6 x14))) x13)) => (@and_right (@YunPreimage.{u0, u1} x0 x1 x8 x9 x11) (@Not (x6 x11)) x12 (@and_left (@StaticXiang.{u0, u1} x0 x1 x8 x6) (@Exists.{(((max u0 (max u1 u2))) + 1)} (@DynamicXiang.{u0, u1, u2} x0 x1 x2) (fun (x15 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@And (@Eq.{(((max u0 u1)) + 1)} (∀ (x16 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x15) x8) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x16 : x0), (∀ (x17 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x15) x5)))) x7 x13 (@and_right (@YunPreimage.{u0, u1} x0 x1 x8 x9 x13) (x6 x13) x14) x11 (@eq_trans.{((u1) + 1)} x1 (x8 x13) x9 (x8 x11) (@and_left (@YunPreimage.{u0, u1} x0 x1 x8 x9 x13) (x6 x13) x14) (@eq_symm.{((u1) + 1)} x1 (x8 x11) x9 (@and_left (@YunPreimage.{u0, u1} x0 x1 x8 x9 x11) (@Not (x6 x11)) x12))))))) (@and_left (@Exists.{((u0) + 1)} x0 (fun (x13 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x8 x9 x13) (x6 x13)))) (@Exists.{((u0) + 1)} x0 (fun (x13 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x8 x9 x13) (@Not (x6 x13))))) x10)))) (@and_right (@Exists.{((u0) + 1)} x0 (fun (x11 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x8 x9 x11) (x6 x11)))) (@Exists.{((u0) + 1)} x0 (fun (x11 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x8 x9 x11) (@Not (x6 x11))))) x10)))) (fun (x9 : x1) => (fun (x10 : x0) => (fun (x11 : x0) => (fun (x12 : (@YunPreimage.{u0, u1} x0 x1 x8 x9 x10)) => (fun (x13 : (@YunPreimage.{u0, u1} x0 x1 x8 x9 x11)) => (fun (x14 : x2) => (@Exists.rec.{(((max u0 (max u1 u2))) + 1)} (@DynamicXiang.{u0, u1, u2} x0 x1 x2) (fun (x15 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@And (@Eq.{(((max u0 u1)) + 1)} (∀ (x16 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x15) x8) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x16 : x0), (∀ (x17 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x15) x5))) (fun (x15 : (@Exists.{(((max u0 (max u1 u2))) + 1)} (@DynamicXiang.{u0, u1, u2} x0 x1 x2) (fun (x15 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@And (@Eq.{(((max u0 u1)) + 1)} (∀ (x16 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x15) x8) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x16 : x0), (∀ (x17 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x15) x5))))) => (@YunPreimage.{u0, u1} x0 x1 x8 (x8 (x5 x10 x14)) (x5 x11 x14))) (fun (x15 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (fun (x16 : ((fun (x16 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@And (@Eq.{(((max u0 u1)) + 1)} (∀ (x17 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x16) x8) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x17 : x0), (∀ (x18 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x16) x5))) x15)) => (let x17 : (@Eq.{(((max u0 u1)) + 1)} (∀ (x17 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x15) x8) := (@and_left (@Eq.{(((max u0 u1)) + 1)} (∀ (x17 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x15) x8) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x17 : x0), (∀ (x18 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x15) x5) x16); (let x18 : (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x18 : x0), (∀ (x19 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x15) x5) := (@and_right (@Eq.{(((max u0 u1)) + 1)} (∀ (x18 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x15) x8) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x18 : x0), (∀ (x19 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x15) x5) x16); (@eq_trans.{((u1) + 1)} x1 (x8 (x5 x11 x14)) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x15 (x8 x11) x14) (x8 (x5 x10 x14)) (@eq_subst.{(((max u0 u1)) + 1)} (∀ (x19 : x0), x1) (fun (x19 : (∀ (x19 : x0), x1)) => (@Eq.{((u1) + 1)} x1 (x19 (x5 x11 x14)) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x15 (x19 x11) x14))) (@dx_proj.{u0, u1, u2} x0 x1 x2 x15) x8 x17 (@eq_subst.{(((max u0 (max u2 u0))) + 1)} (∀ (x19 : x0), (∀ (x20 : x2), x0)) (fun (x19 : (∀ (x19 : x0), (∀ (x20 : x2), x0))) => (@Eq.{((u1) + 1)} x1 (@dx_proj.{u0, u1, u2} x0 x1 x2 x15 (x19 x11 x14)) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x15 (@dx_proj.{u0, u1, u2} x0 x1 x2 x15 x11) x14))) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x15) x5 x18 (@dx_equivariant.{u0, u1, u2} x0 x1 x2 x15 x11 x14))) (@eq_symm.{((u1) + 1)} x1 (x8 (x5 x10 x14)) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x15 (x8 x11) x14) (@eq_trans.{((u1) + 1)} x1 (x8 (x5 x10 x14)) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x15 (x8 x10) x14) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x15 (x8 x11) x14) (@eq_subst.{(((max u0 u1)) + 1)} (∀ (x19 : x0), x1) (fun (x19 : (∀ (x19 : x0), x1)) => (@Eq.{((u1) + 1)} x1 (x19 (x5 x10 x14)) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x15 (x19 x10) x14))) (@dx_proj.{u0, u1, u2} x0 x1 x2 x15) x8 x17 (@eq_subst.{(((max u0 (max u2 u0))) + 1)} (∀ (x19 : x0), (∀ (x20 : x2), x0)) (fun (x19 : (∀ (x19 : x0), (∀ (x20 : x2), x0))) => (@Eq.{((u1) + 1)} x1 (@dx_proj.{u0, u1, u2} x0 x1 x2 x15 (x19 x10 x14)) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x15 (@dx_proj.{u0, u1, u2} x0 x1 x2 x15 x10) x14))) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x15) x5 x18 (@dx_equivariant.{u0, u1, u2} x0 x1 x2 x15 x10 x14))) (@eq_congr_arg.{((u1) + 1), ((u1) + 1)} x1 x1 (fun (x19 : x1) => (@dx_reduced.{u0, u1, u2} x0 x1 x2 x15 x19 x14)) (x8 x10) (x8 x11) (@eq_trans.{((u1) + 1)} x1 (x8 x10) x9 (x8 x11) x12 (@eq_symm.{((u1) + 1)} x1 (x8 x11) x9 x13)))))))))) (@and_right (@StaticXiang.{u0, u1} x0 x1 x8 x6) (@Exists.{(((max u0 (max u1 u2))) + 1)} (@DynamicXiang.{u0, u1, u2} x0 x1 x2) (fun (x15 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@And (@Eq.{(((max u0 u1)) + 1)} (∀ (x16 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x15) x8) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x16 : x0), (∀ (x17 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x15) x5)))) x7))))))))))))))))))

end
end DaoliKernelV2Export

end WenCone.zi_coherence_to_yun_no_split

namespace WenCone.yun_no_split_to_zi_coherence
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def Not : (∀ (x0 : (Sort 0)), (Sort 0)) :=
  (fun (x0 : (Sort 0)) => (∀ (x1 : x0), @False))

def false_elim.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : @False), x0)) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : @False) => (@False.rec.{u0} (fun (x2 : @False) => x0) x1)))

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

theorem eq_subst.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x2 x3)), (∀ (x5 : (x1 x2)), (x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (∀ (x1 : x0), (Sort 0))) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x2 x3)) => (fun (x5 : (x1 x2)) => (@Eq.rec.{0, u0} x0 x2 (fun (x6 : x0) => (fun (x7 : (@Eq.{u0} x0 x2 x6)) => (x1 x6))) x5 x3 x4)))))))

theorem eq_symm.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : (@Eq.{u0} x0 x1 x2)), (@Eq.{u0} x0 x2 x1))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : (@Eq.{u0} x0 x1 x2)) => (@eq_subst.{u0} x0 (fun (x4 : x0) => (@Eq.{u0} x0 x4 x1)) x1 x2 x3 (@Eq.refl.{u0} x0 x1))))))

inductive And : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | intro : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (∀ (x3 : x1), (@And x0 x1)))))

theorem and_left : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x0))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x0) (fun (x3 : x0) => (fun (x4 : x1) => x3)) x2))))

theorem and_right : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x1))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x1) (fun (x3 : x0) => (fun (x4 : x1) => x4)) x2))))

inductive Or : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | inl : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (@Or x0 x1))))
  | inr : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x1), (@Or x0 x1))))

inductive Exists.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (Sort 0))) where
  | intro : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : (x1 x2)), (@Exists x0 x1)))))

inductive OrderedScale.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (Sort ((u0) + 1))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (∀ (x2 : x0), (∀ (x3 : x0), x0))), (∀ (x3 : (∀ (x3 : x0), (∀ (x4 : x0), (Sort 0)))), (∀ (x4 : x0), (∀ (x5 : (∀ (x5 : x0), (x3 x5 x5))), (∀ (x6 : (∀ (x6 : x0), (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : (x3 x6 x7)), (∀ (x10 : (x3 x7 x8)), (x3 x6 x8))))))), (∀ (x7 : (∀ (x7 : x0), (@Eq.{((u0) + 1)} x0 (x2 x1 x7) x7))), (∀ (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x2 x8 x1) x8))), (∀ (x9 : (∀ (x9 : x0), (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : (x3 x9 x10)), (∀ (x14 : (x3 x11 x12)), (x3 (x2 x9 x11) (x2 x10 x12))))))))), (@OrderedScale x0)))))))))))

def scale_add.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), x0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{((u0) + 1), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => (∀ (x3 : x0), (∀ (x4 : x0), x0))) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x3))))))))) x1)))

def scale_le.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{(imax ((u0) + 1) (max ((u0) + 1) ((0) + 1))), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => (∀ (x3 : x0), (∀ (x4 : x0), (Sort 0)))) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x4))))))))) x1)))

def Box.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : x0), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : x0) => (∀ (x4 : x0), (∀ (x5 : (x1 x3 x4)), (x2 x4)))))))

def Closed.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (∀ (x3 : x0), (∀ (x4 : (x2 x3)), (@Box.{u0} x0 x1 x2 x3))))))

inductive ScaleUnit.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (Sort (((max u0 (max u1 (max u2 u3)))) + 1)))))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (∀ (x4 : x0), x1)), (∀ (x5 : (∀ (x5 : x0), (∀ (x6 : x2), (∀ (x7 : x0), (Sort 0))))), (∀ (x6 : (@OrderedScale.{u3} x3)), (∀ (x7 : (∀ (x7 : x0), x3)), (∀ (x8 : (∀ (x8 : x0), (∀ (x9 : x2), x3))), (∀ (x9 : (∀ (x9 : x0), (∀ (x10 : x2), x3))), (∀ (x10 : x3), (∀ (x11 : (∀ (x11 : x0), (Sort 0))), (∀ (x12 : (∀ (x12 : x0), (∀ (x13 : (x11 x12)), (@scale_le.{u3} x3 x6 x10 (x7 x12))))), (∀ (x13 : (∀ (x13 : x0), (∀ (x14 : x2), (∀ (x15 : x0), (∀ (x16 : (x5 x13 x14 x15)), (@scale_le.{u3} x3 x6 (@scale_add.{u3} x3 x6 (x7 x15) (x9 x13 x14)) (@scale_add.{u3} x3 x6 (x7 x13) (x8 x13 x14)))))))), (@ScaleUnit x0 x1 x2 x3)))))))))))))))

def zi_horizon.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)), (∀ (x5 : x0), x1)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (Sort ((u3) + 1))) => (fun (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (@ScaleUnit.rec.{(max ((u0) + 1) ((u1) + 1)), u0, u1, u2, u3} x0 x1 x2 x3 (fun (x5 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (∀ (x6 : x0), x1)) (fun (x5 : (∀ (x5 : x0), x1)) => (fun (x6 : (∀ (x6 : x0), (∀ (x7 : x2), (∀ (x8 : x0), (Sort 0))))) => (fun (x7 : (@OrderedScale.{u3} x3)) => (fun (x8 : (∀ (x8 : x0), x3)) => (fun (x9 : (∀ (x9 : x0), (∀ (x10 : x2), x3))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x2), x3))) => (fun (x11 : x3) => (fun (x12 : (∀ (x12 : x0), (Sort 0))) => (fun (x13 : (∀ (x13 : x0), (∀ (x14 : (x12 x13)), (@scale_le.{u3} x3 x7 x11 (x8 x13))))) => (fun (x14 : (∀ (x14 : x0), (∀ (x15 : x2), (∀ (x16 : x0), (∀ (x17 : (x6 x14 x15 x16)), (@scale_le.{u3} x3 x7 (@scale_add.{u3} x3 x7 (x8 x16) (x10 x14 x15)) (@scale_add.{u3} x3 x7 (x8 x14) (x9 x14 x15)))))))) => x5)))))))))) x4))))))

def YunPreimage.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : x1), (∀ (x4 : x0), (Sort 0)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : x1) => (fun (x4 : x0) => (@Eq.{((u1) + 1)} x1 (x2 x4) x3))))))

def YunSplitAt.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (∀ (x4 : x1), (Sort 0)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : (∀ (x3 : x0), (Sort 0))) => (fun (x4 : x1) => (@And (@Exists.{((u0) + 1)} x0 (fun (x5 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x2 x4 x5) (x3 x5)))) (@Exists.{((u0) + 1)} x0 (fun (x5 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x2 x4 x5) (@Not (x3 x5)))))))))))

def StaticXiang.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : (∀ (x3 : x0), (Sort 0))) => (@Closed.{u0} x0 (fun (x4 : x0) => (fun (x5 : x0) => (@Eq.{((u1) + 1)} x1 (x2 x4) (x2 x5)))) x3)))))

inductive DynamicXiang.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (Sort (((max u0 (max u1 u2))) + 1))))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (∀ (x3 : x0), x1)), (∀ (x4 : (∀ (x4 : x0), (∀ (x5 : x2), x0))), (∀ (x5 : (∀ (x5 : x1), (∀ (x6 : x2), x1))), (∀ (x6 : (∀ (x6 : x0), (∀ (x7 : x2), (@Eq.{((u1) + 1)} x1 (x3 (x4 x6 x7)) (x5 (x3 x6) x7))))), (@DynamicXiang x0 x1 x2))))))))

def dx_proj.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : x0), x1))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@DynamicXiang.rec.{(max ((u0) + 1) ((u1) + 1)), u0, u1, u2} x0 x1 x2 (fun (x4 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (∀ (x5 : x0), x1)) (fun (x4 : (∀ (x4 : x0), x1)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x1), (∀ (x7 : x2), x1))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x2), (@Eq.{((u1) + 1)} x1 (x4 (x5 x7 x8)) (x6 (x4 x7) x8))))) => x4)))) x3)))))

def dx_micro_next.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : x0), (∀ (x5 : x2), x0)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@DynamicXiang.rec.{(imax ((u0) + 1) (max ((u2) + 1) ((u0) + 1))), u0, u1, u2} x0 x1 x2 (fun (x4 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (∀ (x5 : x0), (∀ (x6 : x2), x0))) (fun (x4 : (∀ (x4 : x0), x1)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x1), (∀ (x7 : x2), x1))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x2), (@Eq.{((u1) + 1)} x1 (x4 (x5 x7 x8)) (x6 (x4 x7) x8))))) => x5)))) x3)))))

def ZiMacroCoherent.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)), (∀ (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))), (∀ (x6 : (∀ (x6 : x0), (Sort 0))), (Sort 0)))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (Sort ((u3) + 1))) => (fun (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x0), (Sort 0))) => (@And (@StaticXiang.{u0, u1} x0 x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4) x6) (@Exists.{(((max u0 (max u1 u2))) + 1)} (@DynamicXiang.{u0, u1, u2} x0 x1 x2) (fun (x7 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@And (@Eq.{(((max u0 u1)) + 1)} (∀ (x8 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x7) (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4)) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x8 : x0), (∀ (x9 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x7) x5))))))))))))

def YunTearFree.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)), (∀ (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))), (∀ (x6 : (∀ (x6 : x0), (Sort 0))), (Sort 0)))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (Sort ((u3) + 1))) => (fun (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x0), (Sort 0))) => (@And (∀ (x7 : x1), (@Not (@YunSplitAt.{u0, u1} x0 x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4) x6 x7))) (∀ (x7 : x1), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (@YunPreimage.{u0, u1} x0 x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4) x7 x8)), (∀ (x11 : (@YunPreimage.{u0, u1} x0 x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4) x7 x9)), (∀ (x12 : x2), (@YunPreimage.{u0, u1} x0 x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4) (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4 (x5 x8 x12)) (x5 x9 x12))))))))))))))))

theorem yun_no_split_to_zi_coherence.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)), (∀ (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))), (∀ (x6 : (∀ (x6 : x0), (Sort 0))), (∀ (x7 : (∀ (x7 : x0), (@Or (x6 x7) (@Not (x6 x7))))), (∀ (x8 : (∀ (x8 : x1), x0)), (∀ (x9 : (∀ (x9 : x1), (@Eq.{((u1) + 1)} x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4 (x8 x9)) x9))), (∀ (x10 : (@YunTearFree.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6)), (@ZiMacroCoherent.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6)))))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (Sort ((u3) + 1))) => (fun (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x0), (Sort 0))) => (fun (x7 : (∀ (x7 : x0), (@Or (x6 x7) (@Not (x6 x7))))) => (fun (x8 : (∀ (x8 : x1), x0)) => (fun (x9 : (∀ (x9 : x1), (@Eq.{((u1) + 1)} x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4 (x8 x9)) x9))) => (fun (x10 : (@YunTearFree.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6)) => (let x11 : (∀ (x11 : x0), x1) := (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4); (@And.intro (@StaticXiang.{u0, u1} x0 x1 x11 x6) (@Exists.{(((max u0 (max u1 u2))) + 1)} (@DynamicXiang.{u0, u1, u2} x0 x1 x2) (fun (x12 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@And (@Eq.{(((max u0 u1)) + 1)} (∀ (x13 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x12) x11) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x13 : x0), (∀ (x14 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x12) x5)))) (fun (x12 : x0) => (fun (x13 : (x6 x12)) => (fun (x14 : x0) => (fun (x15 : (@Eq.{((u1) + 1)} x1 (x11 x12) (x11 x14))) => (@Or.rec (x6 x14) (@Not (x6 x14)) (fun (x16 : (@Or (x6 x14) (@Not (x6 x14)))) => (x6 x14)) (fun (x16 : (x6 x14)) => x16) (fun (x16 : (@Not (x6 x14))) => (@false_elim.{0} (x6 x14) (@and_left (∀ (x17 : x1), (@Not (@YunSplitAt.{u0, u1} x0 x1 x11 x6 x17))) (∀ (x17 : x1), (∀ (x18 : x0), (∀ (x19 : x0), (∀ (x20 : (@YunPreimage.{u0, u1} x0 x1 x11 x17 x18)), (∀ (x21 : (@YunPreimage.{u0, u1} x0 x1 x11 x17 x19)), (∀ (x22 : x2), (@YunPreimage.{u0, u1} x0 x1 x11 (x11 (x5 x18 x22)) (x5 x19 x22)))))))) x10 (x11 x12) (@And.intro (@Exists.{((u0) + 1)} x0 (fun (x17 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x11 (x11 x12) x17) (x6 x17)))) (@Exists.{((u0) + 1)} x0 (fun (x17 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x11 (x11 x12) x17) (@Not (x6 x17))))) (@Exists.intro.{((u0) + 1)} x0 (fun (x17 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x11 (x11 x12) x17) (x6 x17))) x12 (@And.intro (@YunPreimage.{u0, u1} x0 x1 x11 (x11 x12) x12) (x6 x12) (@Eq.refl.{((u1) + 1)} x1 (x11 x12)) x13)) (@Exists.intro.{((u0) + 1)} x0 (fun (x17 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x11 (x11 x12) x17) (@Not (x6 x17)))) x14 (@And.intro (@YunPreimage.{u0, u1} x0 x1 x11 (x11 x12) x14) (@Not (x6 x14)) (@eq_symm.{((u1) + 1)} x1 (x11 x12) (x11 x14) x15) x16)))))) (x7 x14)))))) (@Exists.intro.{(((max u0 (max u1 u2))) + 1)} (@DynamicXiang.{u0, u1, u2} x0 x1 x2) (fun (x12 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@And (@Eq.{(((max u0 u1)) + 1)} (∀ (x13 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x12) x11) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x13 : x0), (∀ (x14 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x12) x5))) (@DynamicXiang.mk.{u0, u1, u2} x0 x1 x2 x11 x5 (fun (x12 : x1) => (fun (x13 : x2) => (x11 (x5 (x8 x12) x13)))) (fun (x12 : x0) => (fun (x13 : x2) => (@and_right (∀ (x14 : x1), (@Not (@YunSplitAt.{u0, u1} x0 x1 x11 x6 x14))) (∀ (x14 : x1), (∀ (x15 : x0), (∀ (x16 : x0), (∀ (x17 : (@YunPreimage.{u0, u1} x0 x1 x11 x14 x15)), (∀ (x18 : (@YunPreimage.{u0, u1} x0 x1 x11 x14 x16)), (∀ (x19 : x2), (@YunPreimage.{u0, u1} x0 x1 x11 (x11 (x5 x15 x19)) (x5 x16 x19)))))))) x10 (x11 x12) (x8 (x11 x12)) x12 (x9 (x11 x12)) (@Eq.refl.{((u1) + 1)} x1 (x11 x12)) x13)))) (@And.intro (@Eq.{(((max u0 u1)) + 1)} (∀ (x12 : x0), x1) x11 x11) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x12 : x0), (∀ (x13 : x2), x0)) x5 x5) (@Eq.refl.{(((max u0 u1)) + 1)} (∀ (x12 : x0), x1) x11) (@Eq.refl.{(((max u0 (max u2 u0))) + 1)} (∀ (x12 : x0), (∀ (x13 : x2), x0)) x5))))))))))))))))

end
end DaoliKernelV2Export

end WenCone.yun_no_split_to_zi_coherence

namespace WenCone.zi_coherence_iff_yun_no_split
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def Not : (∀ (x0 : (Sort 0)), (Sort 0)) :=
  (fun (x0 : (Sort 0)) => (∀ (x1 : x0), @False))

def false_elim.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : @False), x0)) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : @False) => (@False.rec.{u0} (fun (x2 : @False) => x0) x1)))

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

theorem eq_subst.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x2 x3)), (∀ (x5 : (x1 x2)), (x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (∀ (x1 : x0), (Sort 0))) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x2 x3)) => (fun (x5 : (x1 x2)) => (@Eq.rec.{0, u0} x0 x2 (fun (x6 : x0) => (fun (x7 : (@Eq.{u0} x0 x2 x6)) => (x1 x6))) x5 x3 x4)))))))

theorem eq_symm.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : (@Eq.{u0} x0 x1 x2)), (@Eq.{u0} x0 x2 x1))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : (@Eq.{u0} x0 x1 x2)) => (@eq_subst.{u0} x0 (fun (x4 : x0) => (@Eq.{u0} x0 x4 x1)) x1 x2 x3 (@Eq.refl.{u0} x0 x1))))))

theorem eq_trans.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x1 x2)), (∀ (x5 : (@Eq.{u0} x0 x2 x3)), (@Eq.{u0} x0 x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x1 x2)) => (fun (x5 : (@Eq.{u0} x0 x2 x3)) => (@eq_subst.{u0} x0 (fun (x6 : x0) => (@Eq.{u0} x0 x1 x6)) x2 x3 x5 x4)))))))

theorem eq_congr_arg.{u0, u1} : (∀ (x0 : (Sort u0)), (∀ (x1 : (Sort u1)), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : (@Eq.{u0} x0 x3 x4)), (@Eq.{u1} x1 (x2 x3) (x2 x4)))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (Sort u1)) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : (@Eq.{u0} x0 x3 x4)) => (@eq_subst.{u0} x0 (fun (x6 : x0) => (@Eq.{u1} x1 (x2 x3) (x2 x6))) x3 x4 x5 (@Eq.refl.{u1} x1 (x2 x3)))))))))

inductive And : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | intro : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (∀ (x3 : x1), (@And x0 x1)))))

theorem and_left : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x0))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x0) (fun (x3 : x0) => (fun (x4 : x1) => x3)) x2))))

theorem and_right : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x1))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x1) (fun (x3 : x0) => (fun (x4 : x1) => x4)) x2))))

inductive Or : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | inl : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (@Or x0 x1))))
  | inr : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x1), (@Or x0 x1))))

inductive Exists.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (Sort 0))) where
  | intro : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : (x1 x2)), (@Exists x0 x1)))))

inductive OrderedScale.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (Sort ((u0) + 1))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (∀ (x2 : x0), (∀ (x3 : x0), x0))), (∀ (x3 : (∀ (x3 : x0), (∀ (x4 : x0), (Sort 0)))), (∀ (x4 : x0), (∀ (x5 : (∀ (x5 : x0), (x3 x5 x5))), (∀ (x6 : (∀ (x6 : x0), (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : (x3 x6 x7)), (∀ (x10 : (x3 x7 x8)), (x3 x6 x8))))))), (∀ (x7 : (∀ (x7 : x0), (@Eq.{((u0) + 1)} x0 (x2 x1 x7) x7))), (∀ (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x2 x8 x1) x8))), (∀ (x9 : (∀ (x9 : x0), (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : (x3 x9 x10)), (∀ (x14 : (x3 x11 x12)), (x3 (x2 x9 x11) (x2 x10 x12))))))))), (@OrderedScale x0)))))))))))

def scale_add.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), x0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{((u0) + 1), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => (∀ (x3 : x0), (∀ (x4 : x0), x0))) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x3))))))))) x1)))

def scale_le.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{(imax ((u0) + 1) (max ((u0) + 1) ((0) + 1))), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => (∀ (x3 : x0), (∀ (x4 : x0), (Sort 0)))) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x4))))))))) x1)))

def Box.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : x0), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : x0) => (∀ (x4 : x0), (∀ (x5 : (x1 x3 x4)), (x2 x4)))))))

def Closed.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (∀ (x3 : x0), (∀ (x4 : (x2 x3)), (@Box.{u0} x0 x1 x2 x3))))))

inductive ScaleUnit.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (Sort (((max u0 (max u1 (max u2 u3)))) + 1)))))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (∀ (x4 : x0), x1)), (∀ (x5 : (∀ (x5 : x0), (∀ (x6 : x2), (∀ (x7 : x0), (Sort 0))))), (∀ (x6 : (@OrderedScale.{u3} x3)), (∀ (x7 : (∀ (x7 : x0), x3)), (∀ (x8 : (∀ (x8 : x0), (∀ (x9 : x2), x3))), (∀ (x9 : (∀ (x9 : x0), (∀ (x10 : x2), x3))), (∀ (x10 : x3), (∀ (x11 : (∀ (x11 : x0), (Sort 0))), (∀ (x12 : (∀ (x12 : x0), (∀ (x13 : (x11 x12)), (@scale_le.{u3} x3 x6 x10 (x7 x12))))), (∀ (x13 : (∀ (x13 : x0), (∀ (x14 : x2), (∀ (x15 : x0), (∀ (x16 : (x5 x13 x14 x15)), (@scale_le.{u3} x3 x6 (@scale_add.{u3} x3 x6 (x7 x15) (x9 x13 x14)) (@scale_add.{u3} x3 x6 (x7 x13) (x8 x13 x14)))))))), (@ScaleUnit x0 x1 x2 x3)))))))))))))))

def zi_horizon.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)), (∀ (x5 : x0), x1)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (Sort ((u3) + 1))) => (fun (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (@ScaleUnit.rec.{(max ((u0) + 1) ((u1) + 1)), u0, u1, u2, u3} x0 x1 x2 x3 (fun (x5 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (∀ (x6 : x0), x1)) (fun (x5 : (∀ (x5 : x0), x1)) => (fun (x6 : (∀ (x6 : x0), (∀ (x7 : x2), (∀ (x8 : x0), (Sort 0))))) => (fun (x7 : (@OrderedScale.{u3} x3)) => (fun (x8 : (∀ (x8 : x0), x3)) => (fun (x9 : (∀ (x9 : x0), (∀ (x10 : x2), x3))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x2), x3))) => (fun (x11 : x3) => (fun (x12 : (∀ (x12 : x0), (Sort 0))) => (fun (x13 : (∀ (x13 : x0), (∀ (x14 : (x12 x13)), (@scale_le.{u3} x3 x7 x11 (x8 x13))))) => (fun (x14 : (∀ (x14 : x0), (∀ (x15 : x2), (∀ (x16 : x0), (∀ (x17 : (x6 x14 x15 x16)), (@scale_le.{u3} x3 x7 (@scale_add.{u3} x3 x7 (x8 x16) (x10 x14 x15)) (@scale_add.{u3} x3 x7 (x8 x14) (x9 x14 x15)))))))) => x5)))))))))) x4))))))

def YunPreimage.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : x1), (∀ (x4 : x0), (Sort 0)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : x1) => (fun (x4 : x0) => (@Eq.{((u1) + 1)} x1 (x2 x4) x3))))))

def YunSplitAt.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (∀ (x4 : x1), (Sort 0)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : (∀ (x3 : x0), (Sort 0))) => (fun (x4 : x1) => (@And (@Exists.{((u0) + 1)} x0 (fun (x5 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x2 x4 x5) (x3 x5)))) (@Exists.{((u0) + 1)} x0 (fun (x5 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x2 x4 x5) (@Not (x3 x5)))))))))))

def StaticXiang.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : (∀ (x3 : x0), (Sort 0))) => (@Closed.{u0} x0 (fun (x4 : x0) => (fun (x5 : x0) => (@Eq.{((u1) + 1)} x1 (x2 x4) (x2 x5)))) x3)))))

inductive DynamicXiang.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (Sort (((max u0 (max u1 u2))) + 1))))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (∀ (x3 : x0), x1)), (∀ (x4 : (∀ (x4 : x0), (∀ (x5 : x2), x0))), (∀ (x5 : (∀ (x5 : x1), (∀ (x6 : x2), x1))), (∀ (x6 : (∀ (x6 : x0), (∀ (x7 : x2), (@Eq.{((u1) + 1)} x1 (x3 (x4 x6 x7)) (x5 (x3 x6) x7))))), (@DynamicXiang x0 x1 x2))))))))

def dx_proj.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : x0), x1))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@DynamicXiang.rec.{(max ((u0) + 1) ((u1) + 1)), u0, u1, u2} x0 x1 x2 (fun (x4 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (∀ (x5 : x0), x1)) (fun (x4 : (∀ (x4 : x0), x1)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x1), (∀ (x7 : x2), x1))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x2), (@Eq.{((u1) + 1)} x1 (x4 (x5 x7 x8)) (x6 (x4 x7) x8))))) => x4)))) x3)))))

def dx_micro_next.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : x0), (∀ (x5 : x2), x0)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@DynamicXiang.rec.{(imax ((u0) + 1) (max ((u2) + 1) ((u0) + 1))), u0, u1, u2} x0 x1 x2 (fun (x4 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (∀ (x5 : x0), (∀ (x6 : x2), x0))) (fun (x4 : (∀ (x4 : x0), x1)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x1), (∀ (x7 : x2), x1))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x2), (@Eq.{((u1) + 1)} x1 (x4 (x5 x7 x8)) (x6 (x4 x7) x8))))) => x5)))) x3)))))

def dx_reduced.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : x1), (∀ (x5 : x2), x1)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@DynamicXiang.rec.{(imax ((u1) + 1) (max ((u2) + 1) ((u1) + 1))), u0, u1, u2} x0 x1 x2 (fun (x4 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (∀ (x5 : x1), (∀ (x6 : x2), x1))) (fun (x4 : (∀ (x4 : x0), x1)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x1), (∀ (x7 : x2), x1))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x2), (@Eq.{((u1) + 1)} x1 (x4 (x5 x7 x8)) (x6 (x4 x7) x8))))) => x6)))) x3)))))

theorem dx_equivariant.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : x0), (∀ (x5 : x2), (@Eq.{((u1) + 1)} x1 (@dx_proj.{u0, u1, u2} x0 x1 x2 x3 (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x3 x4 x5)) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x3 (@dx_proj.{u0, u1, u2} x0 x1 x2 x3 x4) x5)))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (fun (x4 : x0) => (fun (x5 : x2) => (@DynamicXiang.rec.{0, u0, u1, u2} x0 x1 x2 (fun (x6 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@Eq.{((u1) + 1)} x1 (@dx_proj.{u0, u1, u2} x0 x1 x2 x6 (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x6 x4 x5)) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x6 (@dx_proj.{u0, u1, u2} x0 x1 x2 x6 x4) x5))) (fun (x6 : (∀ (x6 : x0), x1)) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x2), x0))) => (fun (x8 : (∀ (x8 : x1), (∀ (x9 : x2), x1))) => (fun (x9 : (∀ (x9 : x0), (∀ (x10 : x2), (@Eq.{((u1) + 1)} x1 (x6 (x7 x9 x10)) (x8 (x6 x9) x10))))) => (x9 x4 x5))))) x3)))))))

def ZiMacroCoherent.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)), (∀ (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))), (∀ (x6 : (∀ (x6 : x0), (Sort 0))), (Sort 0)))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (Sort ((u3) + 1))) => (fun (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x0), (Sort 0))) => (@And (@StaticXiang.{u0, u1} x0 x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4) x6) (@Exists.{(((max u0 (max u1 u2))) + 1)} (@DynamicXiang.{u0, u1, u2} x0 x1 x2) (fun (x7 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@And (@Eq.{(((max u0 u1)) + 1)} (∀ (x8 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x7) (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4)) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x8 : x0), (∀ (x9 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x7) x5))))))))))))

def YunTearFree.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)), (∀ (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))), (∀ (x6 : (∀ (x6 : x0), (Sort 0))), (Sort 0)))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (Sort ((u3) + 1))) => (fun (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x0), (Sort 0))) => (@And (∀ (x7 : x1), (@Not (@YunSplitAt.{u0, u1} x0 x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4) x6 x7))) (∀ (x7 : x1), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (@YunPreimage.{u0, u1} x0 x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4) x7 x8)), (∀ (x11 : (@YunPreimage.{u0, u1} x0 x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4) x7 x9)), (∀ (x12 : x2), (@YunPreimage.{u0, u1} x0 x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4) (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4 (x5 x8 x12)) (x5 x9 x12))))))))))))))))

theorem zi_coherence_to_yun_no_split.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)), (∀ (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))), (∀ (x6 : (∀ (x6 : x0), (Sort 0))), (∀ (x7 : (@ZiMacroCoherent.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6)), (@YunTearFree.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (Sort ((u3) + 1))) => (fun (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x0), (Sort 0))) => (fun (x7 : (@ZiMacroCoherent.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6)) => (let x8 : (∀ (x8 : x0), x1) := (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4); (@And.intro (∀ (x9 : x1), (@Not (@YunSplitAt.{u0, u1} x0 x1 x8 x6 x9))) (∀ (x9 : x1), (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : (@YunPreimage.{u0, u1} x0 x1 x8 x9 x10)), (∀ (x13 : (@YunPreimage.{u0, u1} x0 x1 x8 x9 x11)), (∀ (x14 : x2), (@YunPreimage.{u0, u1} x0 x1 x8 (x8 (x5 x10 x14)) (x5 x11 x14)))))))) (fun (x9 : x1) => (fun (x10 : (@YunSplitAt.{u0, u1} x0 x1 x8 x6 x9)) => (@Exists.rec.{((u0) + 1)} x0 (fun (x11 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x8 x9 x11) (@Not (x6 x11)))) (fun (x11 : (@Exists.{((u0) + 1)} x0 (fun (x11 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x8 x9 x11) (@Not (x6 x11)))))) => @False) (fun (x11 : x0) => (fun (x12 : ((fun (x12 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x8 x9 x12) (@Not (x6 x12)))) x11)) => (@Exists.rec.{((u0) + 1)} x0 (fun (x13 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x8 x9 x13) (x6 x13))) (fun (x13 : (@Exists.{((u0) + 1)} x0 (fun (x13 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x8 x9 x13) (x6 x13))))) => @False) (fun (x13 : x0) => (fun (x14 : ((fun (x14 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x8 x9 x14) (x6 x14))) x13)) => (@and_right (@YunPreimage.{u0, u1} x0 x1 x8 x9 x11) (@Not (x6 x11)) x12 (@and_left (@StaticXiang.{u0, u1} x0 x1 x8 x6) (@Exists.{(((max u0 (max u1 u2))) + 1)} (@DynamicXiang.{u0, u1, u2} x0 x1 x2) (fun (x15 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@And (@Eq.{(((max u0 u1)) + 1)} (∀ (x16 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x15) x8) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x16 : x0), (∀ (x17 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x15) x5)))) x7 x13 (@and_right (@YunPreimage.{u0, u1} x0 x1 x8 x9 x13) (x6 x13) x14) x11 (@eq_trans.{((u1) + 1)} x1 (x8 x13) x9 (x8 x11) (@and_left (@YunPreimage.{u0, u1} x0 x1 x8 x9 x13) (x6 x13) x14) (@eq_symm.{((u1) + 1)} x1 (x8 x11) x9 (@and_left (@YunPreimage.{u0, u1} x0 x1 x8 x9 x11) (@Not (x6 x11)) x12))))))) (@and_left (@Exists.{((u0) + 1)} x0 (fun (x13 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x8 x9 x13) (x6 x13)))) (@Exists.{((u0) + 1)} x0 (fun (x13 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x8 x9 x13) (@Not (x6 x13))))) x10)))) (@and_right (@Exists.{((u0) + 1)} x0 (fun (x11 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x8 x9 x11) (x6 x11)))) (@Exists.{((u0) + 1)} x0 (fun (x11 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x8 x9 x11) (@Not (x6 x11))))) x10)))) (fun (x9 : x1) => (fun (x10 : x0) => (fun (x11 : x0) => (fun (x12 : (@YunPreimage.{u0, u1} x0 x1 x8 x9 x10)) => (fun (x13 : (@YunPreimage.{u0, u1} x0 x1 x8 x9 x11)) => (fun (x14 : x2) => (@Exists.rec.{(((max u0 (max u1 u2))) + 1)} (@DynamicXiang.{u0, u1, u2} x0 x1 x2) (fun (x15 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@And (@Eq.{(((max u0 u1)) + 1)} (∀ (x16 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x15) x8) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x16 : x0), (∀ (x17 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x15) x5))) (fun (x15 : (@Exists.{(((max u0 (max u1 u2))) + 1)} (@DynamicXiang.{u0, u1, u2} x0 x1 x2) (fun (x15 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@And (@Eq.{(((max u0 u1)) + 1)} (∀ (x16 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x15) x8) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x16 : x0), (∀ (x17 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x15) x5))))) => (@YunPreimage.{u0, u1} x0 x1 x8 (x8 (x5 x10 x14)) (x5 x11 x14))) (fun (x15 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (fun (x16 : ((fun (x16 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@And (@Eq.{(((max u0 u1)) + 1)} (∀ (x17 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x16) x8) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x17 : x0), (∀ (x18 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x16) x5))) x15)) => (let x17 : (@Eq.{(((max u0 u1)) + 1)} (∀ (x17 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x15) x8) := (@and_left (@Eq.{(((max u0 u1)) + 1)} (∀ (x17 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x15) x8) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x17 : x0), (∀ (x18 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x15) x5) x16); (let x18 : (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x18 : x0), (∀ (x19 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x15) x5) := (@and_right (@Eq.{(((max u0 u1)) + 1)} (∀ (x18 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x15) x8) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x18 : x0), (∀ (x19 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x15) x5) x16); (@eq_trans.{((u1) + 1)} x1 (x8 (x5 x11 x14)) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x15 (x8 x11) x14) (x8 (x5 x10 x14)) (@eq_subst.{(((max u0 u1)) + 1)} (∀ (x19 : x0), x1) (fun (x19 : (∀ (x19 : x0), x1)) => (@Eq.{((u1) + 1)} x1 (x19 (x5 x11 x14)) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x15 (x19 x11) x14))) (@dx_proj.{u0, u1, u2} x0 x1 x2 x15) x8 x17 (@eq_subst.{(((max u0 (max u2 u0))) + 1)} (∀ (x19 : x0), (∀ (x20 : x2), x0)) (fun (x19 : (∀ (x19 : x0), (∀ (x20 : x2), x0))) => (@Eq.{((u1) + 1)} x1 (@dx_proj.{u0, u1, u2} x0 x1 x2 x15 (x19 x11 x14)) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x15 (@dx_proj.{u0, u1, u2} x0 x1 x2 x15 x11) x14))) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x15) x5 x18 (@dx_equivariant.{u0, u1, u2} x0 x1 x2 x15 x11 x14))) (@eq_symm.{((u1) + 1)} x1 (x8 (x5 x10 x14)) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x15 (x8 x11) x14) (@eq_trans.{((u1) + 1)} x1 (x8 (x5 x10 x14)) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x15 (x8 x10) x14) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x15 (x8 x11) x14) (@eq_subst.{(((max u0 u1)) + 1)} (∀ (x19 : x0), x1) (fun (x19 : (∀ (x19 : x0), x1)) => (@Eq.{((u1) + 1)} x1 (x19 (x5 x10 x14)) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x15 (x19 x10) x14))) (@dx_proj.{u0, u1, u2} x0 x1 x2 x15) x8 x17 (@eq_subst.{(((max u0 (max u2 u0))) + 1)} (∀ (x19 : x0), (∀ (x20 : x2), x0)) (fun (x19 : (∀ (x19 : x0), (∀ (x20 : x2), x0))) => (@Eq.{((u1) + 1)} x1 (@dx_proj.{u0, u1, u2} x0 x1 x2 x15 (x19 x10 x14)) (@dx_reduced.{u0, u1, u2} x0 x1 x2 x15 (@dx_proj.{u0, u1, u2} x0 x1 x2 x15 x10) x14))) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x15) x5 x18 (@dx_equivariant.{u0, u1, u2} x0 x1 x2 x15 x10 x14))) (@eq_congr_arg.{((u1) + 1), ((u1) + 1)} x1 x1 (fun (x19 : x1) => (@dx_reduced.{u0, u1, u2} x0 x1 x2 x15 x19 x14)) (x8 x10) (x8 x11) (@eq_trans.{((u1) + 1)} x1 (x8 x10) x9 (x8 x11) x12 (@eq_symm.{((u1) + 1)} x1 (x8 x11) x9 x13)))))))))) (@and_right (@StaticXiang.{u0, u1} x0 x1 x8 x6) (@Exists.{(((max u0 (max u1 u2))) + 1)} (@DynamicXiang.{u0, u1, u2} x0 x1 x2) (fun (x15 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@And (@Eq.{(((max u0 u1)) + 1)} (∀ (x16 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x15) x8) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x16 : x0), (∀ (x17 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x15) x5)))) x7))))))))))))))))))

theorem yun_no_split_to_zi_coherence.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)), (∀ (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))), (∀ (x6 : (∀ (x6 : x0), (Sort 0))), (∀ (x7 : (∀ (x7 : x0), (@Or (x6 x7) (@Not (x6 x7))))), (∀ (x8 : (∀ (x8 : x1), x0)), (∀ (x9 : (∀ (x9 : x1), (@Eq.{((u1) + 1)} x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4 (x8 x9)) x9))), (∀ (x10 : (@YunTearFree.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6)), (@ZiMacroCoherent.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6)))))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (Sort ((u3) + 1))) => (fun (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x0), (Sort 0))) => (fun (x7 : (∀ (x7 : x0), (@Or (x6 x7) (@Not (x6 x7))))) => (fun (x8 : (∀ (x8 : x1), x0)) => (fun (x9 : (∀ (x9 : x1), (@Eq.{((u1) + 1)} x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4 (x8 x9)) x9))) => (fun (x10 : (@YunTearFree.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6)) => (let x11 : (∀ (x11 : x0), x1) := (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4); (@And.intro (@StaticXiang.{u0, u1} x0 x1 x11 x6) (@Exists.{(((max u0 (max u1 u2))) + 1)} (@DynamicXiang.{u0, u1, u2} x0 x1 x2) (fun (x12 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@And (@Eq.{(((max u0 u1)) + 1)} (∀ (x13 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x12) x11) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x13 : x0), (∀ (x14 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x12) x5)))) (fun (x12 : x0) => (fun (x13 : (x6 x12)) => (fun (x14 : x0) => (fun (x15 : (@Eq.{((u1) + 1)} x1 (x11 x12) (x11 x14))) => (@Or.rec (x6 x14) (@Not (x6 x14)) (fun (x16 : (@Or (x6 x14) (@Not (x6 x14)))) => (x6 x14)) (fun (x16 : (x6 x14)) => x16) (fun (x16 : (@Not (x6 x14))) => (@false_elim.{0} (x6 x14) (@and_left (∀ (x17 : x1), (@Not (@YunSplitAt.{u0, u1} x0 x1 x11 x6 x17))) (∀ (x17 : x1), (∀ (x18 : x0), (∀ (x19 : x0), (∀ (x20 : (@YunPreimage.{u0, u1} x0 x1 x11 x17 x18)), (∀ (x21 : (@YunPreimage.{u0, u1} x0 x1 x11 x17 x19)), (∀ (x22 : x2), (@YunPreimage.{u0, u1} x0 x1 x11 (x11 (x5 x18 x22)) (x5 x19 x22)))))))) x10 (x11 x12) (@And.intro (@Exists.{((u0) + 1)} x0 (fun (x17 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x11 (x11 x12) x17) (x6 x17)))) (@Exists.{((u0) + 1)} x0 (fun (x17 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x11 (x11 x12) x17) (@Not (x6 x17))))) (@Exists.intro.{((u0) + 1)} x0 (fun (x17 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x11 (x11 x12) x17) (x6 x17))) x12 (@And.intro (@YunPreimage.{u0, u1} x0 x1 x11 (x11 x12) x12) (x6 x12) (@Eq.refl.{((u1) + 1)} x1 (x11 x12)) x13)) (@Exists.intro.{((u0) + 1)} x0 (fun (x17 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x11 (x11 x12) x17) (@Not (x6 x17)))) x14 (@And.intro (@YunPreimage.{u0, u1} x0 x1 x11 (x11 x12) x14) (@Not (x6 x14)) (@eq_symm.{((u1) + 1)} x1 (x11 x12) (x11 x14) x15) x16)))))) (x7 x14)))))) (@Exists.intro.{(((max u0 (max u1 u2))) + 1)} (@DynamicXiang.{u0, u1, u2} x0 x1 x2) (fun (x12 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@And (@Eq.{(((max u0 u1)) + 1)} (∀ (x13 : x0), x1) (@dx_proj.{u0, u1, u2} x0 x1 x2 x12) x11) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x13 : x0), (∀ (x14 : x2), x0)) (@dx_micro_next.{u0, u1, u2} x0 x1 x2 x12) x5))) (@DynamicXiang.mk.{u0, u1, u2} x0 x1 x2 x11 x5 (fun (x12 : x1) => (fun (x13 : x2) => (x11 (x5 (x8 x12) x13)))) (fun (x12 : x0) => (fun (x13 : x2) => (@and_right (∀ (x14 : x1), (@Not (@YunSplitAt.{u0, u1} x0 x1 x11 x6 x14))) (∀ (x14 : x1), (∀ (x15 : x0), (∀ (x16 : x0), (∀ (x17 : (@YunPreimage.{u0, u1} x0 x1 x11 x14 x15)), (∀ (x18 : (@YunPreimage.{u0, u1} x0 x1 x11 x14 x16)), (∀ (x19 : x2), (@YunPreimage.{u0, u1} x0 x1 x11 (x11 (x5 x15 x19)) (x5 x16 x19)))))))) x10 (x11 x12) (x8 (x11 x12)) x12 (x9 (x11 x12)) (@Eq.refl.{((u1) + 1)} x1 (x11 x12)) x13)))) (@And.intro (@Eq.{(((max u0 u1)) + 1)} (∀ (x12 : x0), x1) x11 x11) (@Eq.{(((max u0 (max u2 u0))) + 1)} (∀ (x12 : x0), (∀ (x13 : x2), x0)) x5 x5) (@Eq.refl.{(((max u0 u1)) + 1)} (∀ (x12 : x0), x1) x11) (@Eq.refl.{(((max u0 (max u2 u0))) + 1)} (∀ (x12 : x0), (∀ (x13 : x2), x0)) x5))))))))))))))))

theorem zi_coherence_iff_yun_no_split.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)), (∀ (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))), (∀ (x6 : (∀ (x6 : x0), (Sort 0))), (∀ (x7 : (∀ (x7 : x0), (@Or (x6 x7) (@Not (x6 x7))))), (∀ (x8 : (∀ (x8 : x1), x0)), (∀ (x9 : (∀ (x9 : x1), (@Eq.{((u1) + 1)} x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4 (x8 x9)) x9))), (@And (∀ (x10 : (@ZiMacroCoherent.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6)), (@YunTearFree.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6)) (∀ (x10 : (@YunTearFree.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6)), (@ZiMacroCoherent.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6))))))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (Sort ((u3) + 1))) => (fun (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x0), (Sort 0))) => (fun (x7 : (∀ (x7 : x0), (@Or (x6 x7) (@Not (x6 x7))))) => (fun (x8 : (∀ (x8 : x1), x0)) => (fun (x9 : (∀ (x9 : x1), (@Eq.{((u1) + 1)} x1 (@zi_horizon.{u0, u1, u2, u3} x0 x1 x2 x3 x4 (x8 x9)) x9))) => (@And.intro (∀ (x10 : (@ZiMacroCoherent.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6)), (@YunTearFree.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6)) (∀ (x10 : (@YunTearFree.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6)), (@ZiMacroCoherent.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6)) (fun (x10 : (@ZiMacroCoherent.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6)) => (@zi_coherence_to_yun_no_split.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6 x10)) (fun (x10 : (@YunTearFree.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6)) => (@yun_no_split_to_zi_coherence.{u0, u1, u2, u3} x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10)))))))))))))

end
end DaoliKernelV2Export

end WenCone.zi_coherence_iff_yun_no_split

namespace WenCone.inner_split_penetrates_macro
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def Not : (∀ (x0 : (Sort 0)), (Sort 0)) :=
  (fun (x0 : (Sort 0)) => (∀ (x1 : x0), @False))

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

theorem eq_subst.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x2 x3)), (∀ (x5 : (x1 x2)), (x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (∀ (x1 : x0), (Sort 0))) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x2 x3)) => (fun (x5 : (x1 x2)) => (@Eq.rec.{0, u0} x0 x2 (fun (x6 : x0) => (fun (x7 : (@Eq.{u0} x0 x2 x6)) => (x1 x6))) x5 x3 x4)))))))

theorem eq_symm.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : (@Eq.{u0} x0 x1 x2)), (@Eq.{u0} x0 x2 x1))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : (@Eq.{u0} x0 x1 x2)) => (@eq_subst.{u0} x0 (fun (x4 : x0) => (@Eq.{u0} x0 x4 x1)) x1 x2 x3 (@Eq.refl.{u0} x0 x1))))))

theorem eq_trans.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x1 x2)), (∀ (x5 : (@Eq.{u0} x0 x2 x3)), (@Eq.{u0} x0 x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x1 x2)) => (fun (x5 : (@Eq.{u0} x0 x2 x3)) => (@eq_subst.{u0} x0 (fun (x6 : x0) => (@Eq.{u0} x0 x1 x6)) x2 x3 x5 x4)))))))

theorem eq_congr_arg.{u0, u1} : (∀ (x0 : (Sort u0)), (∀ (x1 : (Sort u1)), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : (@Eq.{u0} x0 x3 x4)), (@Eq.{u1} x1 (x2 x3) (x2 x4)))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (Sort u1)) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : (@Eq.{u0} x0 x3 x4)) => (@eq_subst.{u0} x0 (fun (x6 : x0) => (@Eq.{u1} x1 (x2 x3) (x2 x6))) x3 x4 x5 (@Eq.refl.{u1} x1 (x2 x3)))))))))

inductive And : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | intro : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (∀ (x3 : x1), (@And x0 x1)))))

theorem and_left : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x0))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x0) (fun (x3 : x0) => (fun (x4 : x1) => x3)) x2))))

theorem and_right : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x1))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x1) (fun (x3 : x0) => (fun (x4 : x1) => x4)) x2))))

inductive Exists.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (Sort 0))) where
  | intro : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : (x1 x2)), (@Exists x0 x1)))))

def Box.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : x0), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : x0) => (∀ (x4 : x0), (∀ (x5 : (x1 x3 x4)), (x2 x4)))))))

def Closed.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (∀ (x3 : x0), (∀ (x4 : (x2 x3)), (@Box.{u0} x0 x1 x2 x3))))))

def YunPreimage.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : x1), (∀ (x4 : x0), (Sort 0)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : x1) => (fun (x4 : x0) => (@Eq.{((u1) + 1)} x1 (x2 x4) x3))))))

def YunSplitAt.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (∀ (x4 : x1), (Sort 0)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : (∀ (x3 : x0), (Sort 0))) => (fun (x4 : x1) => (@And (@Exists.{((u0) + 1)} x0 (fun (x5 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x2 x4 x5) (x3 x5)))) (@Exists.{((u0) + 1)} x0 (fun (x5 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x2 x4 x5) (@Not (x3 x5)))))))))))

def StaticXiang.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : (∀ (x3 : x0), (Sort 0))), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : (∀ (x3 : x0), (Sort 0))) => (@Closed.{u0} x0 (fun (x4 : x0) => (fun (x5 : x0) => (@Eq.{((u1) + 1)} x1 (x2 x4) (x2 x5)))) x3)))))

theorem inner_split_penetrates_macro.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (∀ (x3 : x1), x2)), (∀ (x4 : (∀ (x4 : x0), x1)), (∀ (x5 : (∀ (x5 : x0), (Sort 0))), (∀ (x6 : x1), (∀ (x7 : (@YunSplitAt.{u0, u1} x0 x1 x4 x5 x6)), (@And (@YunSplitAt.{u0, u2} x0 x2 (fun (x8 : x0) => (x3 (x4 x8))) x5 (x3 x6)) (@Not (@StaticXiang.{u0, u2} x0 x2 (fun (x8 : x0) => (x3 (x4 x8))) x5))))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (∀ (x3 : x1), x2)) => (fun (x4 : (∀ (x4 : x0), x1)) => (fun (x5 : (∀ (x5 : x0), (Sort 0))) => (fun (x6 : x1) => (fun (x7 : (@YunSplitAt.{u0, u1} x0 x1 x4 x5 x6)) => (@Exists.rec.{((u0) + 1)} x0 (fun (x8 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x4 x6 x8) (x5 x8))) (fun (x8 : (@Exists.{((u0) + 1)} x0 (fun (x8 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x4 x6 x8) (x5 x8))))) => (@And (@YunSplitAt.{u0, u2} x0 x2 (fun (x9 : x0) => (x3 (x4 x9))) x5 (x3 x6)) (@Not (@StaticXiang.{u0, u2} x0 x2 (fun (x9 : x0) => (x3 (x4 x9))) x5)))) (fun (x8 : x0) => (fun (x9 : ((fun (x9 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x4 x6 x9) (x5 x9))) x8)) => (@Exists.rec.{((u0) + 1)} x0 (fun (x10 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x4 x6 x10) (@Not (x5 x10)))) (fun (x10 : (@Exists.{((u0) + 1)} x0 (fun (x10 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x4 x6 x10) (@Not (x5 x10)))))) => (@And (@YunSplitAt.{u0, u2} x0 x2 (fun (x11 : x0) => (x3 (x4 x11))) x5 (x3 x6)) (@Not (@StaticXiang.{u0, u2} x0 x2 (fun (x11 : x0) => (x3 (x4 x11))) x5)))) (fun (x10 : x0) => (fun (x11 : ((fun (x11 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x4 x6 x11) (@Not (x5 x11)))) x10)) => (let x12 : (@Eq.{((u2) + 1)} x2 (x3 (x4 x8)) (x3 x6)) := (@eq_congr_arg.{((u1) + 1), ((u2) + 1)} x1 x2 x3 (x4 x8) x6 (@and_left (@YunPreimage.{u0, u1} x0 x1 x4 x6 x8) (x5 x8) x9)); (let x13 : (@Eq.{((u2) + 1)} x2 (x3 (x4 x10)) (x3 x6)) := (@eq_congr_arg.{((u1) + 1), ((u2) + 1)} x1 x2 x3 (x4 x10) x6 (@and_left (@YunPreimage.{u0, u1} x0 x1 x4 x6 x10) (@Not (x5 x10)) x11)); (@And.intro (@YunSplitAt.{u0, u2} x0 x2 (fun (x14 : x0) => (x3 (x4 x14))) x5 (x3 x6)) (@Not (@StaticXiang.{u0, u2} x0 x2 (fun (x14 : x0) => (x3 (x4 x14))) x5)) (@And.intro (@Exists.{((u0) + 1)} x0 (fun (x14 : x0) => (@And (@YunPreimage.{u0, u2} x0 x2 (fun (x15 : x0) => (x3 (x4 x15))) (x3 x6) x14) (x5 x14)))) (@Exists.{((u0) + 1)} x0 (fun (x14 : x0) => (@And (@YunPreimage.{u0, u2} x0 x2 (fun (x15 : x0) => (x3 (x4 x15))) (x3 x6) x14) (@Not (x5 x14))))) (@Exists.intro.{((u0) + 1)} x0 (fun (x14 : x0) => (@And (@YunPreimage.{u0, u2} x0 x2 (fun (x15 : x0) => (x3 (x4 x15))) (x3 x6) x14) (x5 x14))) x8 (@And.intro (@YunPreimage.{u0, u2} x0 x2 (fun (x14 : x0) => (x3 (x4 x14))) (x3 x6) x8) (x5 x8) x12 (@and_right (@YunPreimage.{u0, u1} x0 x1 x4 x6 x8) (x5 x8) x9))) (@Exists.intro.{((u0) + 1)} x0 (fun (x14 : x0) => (@And (@YunPreimage.{u0, u2} x0 x2 (fun (x15 : x0) => (x3 (x4 x15))) (x3 x6) x14) (@Not (x5 x14)))) x10 (@And.intro (@YunPreimage.{u0, u2} x0 x2 (fun (x14 : x0) => (x3 (x4 x14))) (x3 x6) x10) (@Not (x5 x10)) x13 (@and_right (@YunPreimage.{u0, u1} x0 x1 x4 x6 x10) (@Not (x5 x10)) x11)))) (fun (x14 : (@StaticXiang.{u0, u2} x0 x2 (fun (x14 : x0) => (x3 (x4 x14))) x5)) => (@and_right (@YunPreimage.{u0, u1} x0 x1 x4 x6 x10) (@Not (x5 x10)) x11 (x14 x8 (@and_right (@YunPreimage.{u0, u1} x0 x1 x4 x6 x8) (x5 x8) x9) x10 (@eq_trans.{((u2) + 1)} x2 (x3 (x4 x8)) (x3 x6) (x3 (x4 x10)) x12 (@eq_symm.{((u2) + 1)} x2 (x3 (x4 x10)) (x3 x6) x13)))))))))) (@and_right (@Exists.{((u0) + 1)} x0 (fun (x10 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x4 x6 x10) (x5 x10)))) (@Exists.{((u0) + 1)} x0 (fun (x10 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x4 x6 x10) (@Not (x5 x10))))) x7)))) (@and_left (@Exists.{((u0) + 1)} x0 (fun (x8 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x4 x6 x8) (x5 x8)))) (@Exists.{((u0) + 1)} x0 (fun (x8 : x0) => (@And (@YunPreimage.{u0, u1} x0 x1 x4 x6 x8) (@Not (x5 x8))))) x7))))))))))

end
end DaoliKernelV2Export

end WenCone.inner_split_penetrates_macro

namespace WenCone.scale_zero_add
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

inductive OrderedScale.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (Sort ((u0) + 1))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (∀ (x2 : x0), (∀ (x3 : x0), x0))), (∀ (x3 : (∀ (x3 : x0), (∀ (x4 : x0), (Sort 0)))), (∀ (x4 : x0), (∀ (x5 : (∀ (x5 : x0), (x3 x5 x5))), (∀ (x6 : (∀ (x6 : x0), (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : (x3 x6 x7)), (∀ (x10 : (x3 x7 x8)), (x3 x6 x8))))))), (∀ (x7 : (∀ (x7 : x0), (@Eq.{((u0) + 1)} x0 (x2 x1 x7) x7))), (∀ (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x2 x8 x1) x8))), (∀ (x9 : (∀ (x9 : x0), (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : (x3 x9 x10)), (∀ (x14 : (x3 x11 x12)), (x3 (x2 x9 x11) (x2 x10 x12))))))))), (@OrderedScale x0)))))))))))

def scale_zero.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), x0)) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{((u0) + 1), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => x0) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x2))))))))) x1)))

def scale_add.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), x0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{((u0) + 1), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => (∀ (x3 : x0), (∀ (x4 : x0), x0))) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x3))))))))) x1)))

theorem scale_zero_add.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (@Eq.{((u0) + 1)} x0 (@scale_add.{u0} x0 x1 (@scale_zero.{u0} x0 x1) x2) x2)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (fun (x2 : x0) => (@OrderedScale.rec.{0, u0} x0 (fun (x3 : (@OrderedScale.{u0} x0)) => (@Eq.{((u0) + 1)} x0 (@scale_add.{u0} x0 x3 (@scale_zero.{u0} x0 x3) x2) x2)) (fun (x3 : x0) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), x0))) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x0), (Sort 0)))) => (fun (x6 : x0) => (fun (x7 : (∀ (x7 : x0), (x5 x7 x7))) => (fun (x8 : (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : x0), (∀ (x11 : (x5 x8 x9)), (∀ (x12 : (x5 x9 x10)), (x5 x8 x10))))))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x4 x3 x9) x9))) => (fun (x10 : (∀ (x10 : x0), (@Eq.{((u0) + 1)} x0 (x4 x10 x3) x10))) => (fun (x11 : (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : x0), (∀ (x15 : (x5 x11 x12)), (∀ (x16 : (x5 x13 x14)), (x5 (x4 x11 x13) (x4 x12 x14))))))))) => (x9 x2)))))))))) x1))))

end
end DaoliKernelV2Export

end WenCone.scale_zero_add

namespace WenCone.scale_add_zero
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

inductive OrderedScale.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (Sort ((u0) + 1))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (∀ (x2 : x0), (∀ (x3 : x0), x0))), (∀ (x3 : (∀ (x3 : x0), (∀ (x4 : x0), (Sort 0)))), (∀ (x4 : x0), (∀ (x5 : (∀ (x5 : x0), (x3 x5 x5))), (∀ (x6 : (∀ (x6 : x0), (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : (x3 x6 x7)), (∀ (x10 : (x3 x7 x8)), (x3 x6 x8))))))), (∀ (x7 : (∀ (x7 : x0), (@Eq.{((u0) + 1)} x0 (x2 x1 x7) x7))), (∀ (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x2 x8 x1) x8))), (∀ (x9 : (∀ (x9 : x0), (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : (x3 x9 x10)), (∀ (x14 : (x3 x11 x12)), (x3 (x2 x9 x11) (x2 x10 x12))))))))), (@OrderedScale x0)))))))))))

def scale_zero.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), x0)) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{((u0) + 1), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => x0) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x2))))))))) x1)))

def scale_add.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), x0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{((u0) + 1), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => (∀ (x3 : x0), (∀ (x4 : x0), x0))) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x3))))))))) x1)))

theorem scale_add_zero.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (@Eq.{((u0) + 1)} x0 (@scale_add.{u0} x0 x1 x2 (@scale_zero.{u0} x0 x1)) x2)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (fun (x2 : x0) => (@OrderedScale.rec.{0, u0} x0 (fun (x3 : (@OrderedScale.{u0} x0)) => (@Eq.{((u0) + 1)} x0 (@scale_add.{u0} x0 x3 x2 (@scale_zero.{u0} x0 x3)) x2)) (fun (x3 : x0) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), x0))) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x0), (Sort 0)))) => (fun (x6 : x0) => (fun (x7 : (∀ (x7 : x0), (x5 x7 x7))) => (fun (x8 : (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : x0), (∀ (x11 : (x5 x8 x9)), (∀ (x12 : (x5 x9 x10)), (x5 x8 x10))))))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x4 x3 x9) x9))) => (fun (x10 : (∀ (x10 : x0), (@Eq.{((u0) + 1)} x0 (x4 x10 x3) x10))) => (fun (x11 : (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : x0), (∀ (x15 : (x5 x11 x12)), (∀ (x16 : (x5 x13 x14)), (x5 (x4 x11 x13) (x4 x12 x14))))))))) => (x10 x2)))))))))) x1))))

end
end DaoliKernelV2Export

end WenCone.scale_add_zero

namespace WenCone.dynamic_shield_absorbs_fast_oscillation
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def Not : (∀ (x0 : (Sort 0)), (Sort 0)) :=
  (fun (x0 : (Sort 0)) => (∀ (x1 : x0), @False))

inductive True : (Sort 0) where
  | intro : @True

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

theorem eq_subst.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x2 x3)), (∀ (x5 : (x1 x2)), (x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (∀ (x1 : x0), (Sort 0))) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x2 x3)) => (fun (x5 : (x1 x2)) => (@Eq.rec.{0, u0} x0 x2 (fun (x6 : x0) => (fun (x7 : (@Eq.{u0} x0 x2 x6)) => (x1 x6))) x5 x3 x4)))))))

theorem eq_symm.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : (@Eq.{u0} x0 x1 x2)), (@Eq.{u0} x0 x2 x1))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : (@Eq.{u0} x0 x1 x2)) => (@eq_subst.{u0} x0 (fun (x4 : x0) => (@Eq.{u0} x0 x4 x1)) x1 x2 x3 (@Eq.refl.{u0} x0 x1))))))

theorem eq_congr_arg.{u0, u1} : (∀ (x0 : (Sort u0)), (∀ (x1 : (Sort u1)), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : (@Eq.{u0} x0 x3 x4)), (@Eq.{u1} x1 (x2 x3) (x2 x4)))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (Sort u1)) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : (@Eq.{u0} x0 x3 x4)) => (@eq_subst.{u0} x0 (fun (x6 : x0) => (@Eq.{u1} x1 (x2 x3) (x2 x6))) x3 x4 x5 (@Eq.refl.{u1} x1 (x2 x3)))))))))

inductive Bool : (Sort ((0) + 1)) where
  | true : @Bool
  | false : @Bool

def bool_is_true : (∀ (x0 : @Bool), (Sort 0)) :=
  (fun (x0 : @Bool) => (@Bool.rec.{((0) + 1)} (fun (x1 : @Bool) => (Sort 0)) @True @False x0))

theorem true_ne_false : (@Not (@Eq.{((0) + 1)} @Bool @Bool.true @Bool.false)) :=
  (fun (x0 : (@Eq.{((0) + 1)} @Bool @Bool.true @Bool.false)) => (@eq_subst.{((0) + 1)} @Bool @bool_is_true @Bool.true @Bool.false x0 @True.intro))

def bool_neg : (∀ (x0 : @Bool), @Bool) :=
  (fun (x0 : @Bool) => (@Bool.rec.{((0) + 1)} (fun (x1 : @Bool) => @Bool) @Bool.false @Bool.true x0))

inductive And : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | intro : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (∀ (x3 : x1), (@And x0 x1)))))

inductive Prod.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (Sort (((max u0 u1)) + 1)))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : x0), (∀ (x3 : x1), (@Prod x0 x1)))))

def prod_fst.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (@Prod.{u0, u1} x0 x1)), x0))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (@Prod.{u0, u1} x0 x1)) => (@Prod.rec.{((u0) + 1), u0, u1} x0 x1 (fun (x3 : (@Prod.{u0, u1} x0 x1)) => x0) (fun (x3 : x0) => (fun (x4 : x1) => x3)) x2))))

def prod_snd.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (@Prod.{u0, u1} x0 x1)), x1))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (@Prod.{u0, u1} x0 x1)) => (@Prod.rec.{((u1) + 1), u0, u1} x0 x1 (fun (x3 : (@Prod.{u0, u1} x0 x1)) => x1) (fun (x3 : x0) => (fun (x4 : x1) => x4)) x2))))

inductive Exists.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (Sort 0))) where
  | intro : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : (x1 x2)), (@Exists x0 x1)))))

inductive Nat : (Sort ((0) + 1)) where
  | zero : @Nat
  | succ : (∀ (x0 : @Nat), @Nat)

theorem bool_ne_neg_self : (∀ (x0 : @Bool), (@Not (@Eq.{((0) + 1)} @Bool x0 (@bool_neg x0)))) :=
  (fun (x0 : @Bool) => (@Bool.rec.{0} (fun (x1 : @Bool) => (@Not (@Eq.{((0) + 1)} @Bool x1 (@bool_neg x1)))) @true_ne_false (fun (x1 : (@Eq.{((0) + 1)} @Bool @Bool.false @Bool.true)) => (@true_ne_false (@eq_symm.{((0) + 1)} @Bool @Bool.false @Bool.true x1))) x0))

def YunPreimage.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : x1), (∀ (x4 : x0), (Sort 0)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : x1) => (fun (x4 : x0) => (@Eq.{((u1) + 1)} x1 (x2 x4) x3))))))

inductive DynamicXiang.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (Sort (((max u0 (max u1 u2))) + 1))))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (∀ (x3 : x0), x1)), (∀ (x4 : (∀ (x4 : x0), (∀ (x5 : x2), x0))), (∀ (x5 : (∀ (x5 : x1), (∀ (x6 : x2), x1))), (∀ (x6 : (∀ (x6 : x0), (∀ (x7 : x2), (@Eq.{((u1) + 1)} x1 (x3 (x4 x6 x7)) (x5 (x3 x6) x7))))), (@DynamicXiang x0 x1 x2))))))))

def dx_proj.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : x0), x1))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@DynamicXiang.rec.{(max ((u0) + 1) ((u1) + 1)), u0, u1, u2} x0 x1 x2 (fun (x4 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (∀ (x5 : x0), x1)) (fun (x4 : (∀ (x4 : x0), x1)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x1), (∀ (x7 : x2), x1))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x2), (@Eq.{((u1) + 1)} x1 (x4 (x5 x7 x8)) (x6 (x4 x7) x8))))) => x4)))) x3)))))

def dx_micro_next.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : x0), (∀ (x5 : x2), x0)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (@DynamicXiang.rec.{(imax ((u0) + 1) (max ((u2) + 1) ((u0) + 1))), u0, u1, u2} x0 x1 x2 (fun (x4 : (@DynamicXiang.{u0, u1, u2} x0 x1 x2)) => (∀ (x5 : x0), (∀ (x6 : x2), x0))) (fun (x4 : (∀ (x4 : x0), x1)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x2), x0))) => (fun (x6 : (∀ (x6 : x1), (∀ (x7 : x2), x1))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x2), (@Eq.{((u1) + 1)} x1 (x4 (x5 x7 x8)) (x6 (x4 x7) x8))))) => x5)))) x3)))))

def shield_micro : (∀ (x0 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)), (∀ (x1 : @Bool), (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool))) :=
  (fun (x0 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)) => (fun (x1 : @Bool) => (@Prod.mk.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool (@Prod.mk.{0, 0} @Nat @Bool (@prod_fst.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x0)) (@bool_neg (@prod_snd.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x0)))) (@prod_snd.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x0))))

theorem dynamic_shield_absorbs_fast_oscillation : (@And (∀ (x0 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)), (∀ (x1 : @Bool), (@Not (@Eq.{((0) + 1)} (@Prod.{0, 0} @Nat @Bool) (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool (@shield_micro x0 x1)) (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x0))))) (@And (∀ (x0 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)), (∀ (x1 : @Bool), (@YunPreimage.{0, 0} (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool) @Nat (fun (x2 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)) => (@prod_fst.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x2))) (@prod_fst.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x0)) (@shield_micro x0 x1)))) (@Exists.{((0) + 1)} (@DynamicXiang.{0, 0, 0} (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool) @Nat @Bool) (fun (x0 : (@DynamicXiang.{0, 0, 0} (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool) @Nat @Bool)) => (@And (@Eq.{((0) + 1)} (∀ (x1 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)), @Nat) (@dx_proj.{0, 0, 0} (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool) @Nat @Bool x0) (fun (x1 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)) => (@prod_fst.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x1)))) (@Eq.{((0) + 1)} (∀ (x1 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)), (∀ (x2 : @Bool), (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool))) (@dx_micro_next.{0, 0, 0} (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool) @Nat @Bool x0) @shield_micro)))))) :=
  (@And.intro (∀ (x0 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)), (∀ (x1 : @Bool), (@Not (@Eq.{((0) + 1)} (@Prod.{0, 0} @Nat @Bool) (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool (@shield_micro x0 x1)) (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x0))))) (@And (∀ (x0 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)), (∀ (x1 : @Bool), (@YunPreimage.{0, 0} (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool) @Nat (fun (x2 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)) => (@prod_fst.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x2))) (@prod_fst.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x0)) (@shield_micro x0 x1)))) (@Exists.{((0) + 1)} (@DynamicXiang.{0, 0, 0} (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool) @Nat @Bool) (fun (x0 : (@DynamicXiang.{0, 0, 0} (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool) @Nat @Bool)) => (@And (@Eq.{((0) + 1)} (∀ (x1 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)), @Nat) (@dx_proj.{0, 0, 0} (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool) @Nat @Bool x0) (fun (x1 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)) => (@prod_fst.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x1)))) (@Eq.{((0) + 1)} (∀ (x1 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)), (∀ (x2 : @Bool), (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool))) (@dx_micro_next.{0, 0, 0} (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool) @Nat @Bool x0) @shield_micro))))) (fun (x0 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)) => (fun (x1 : @Bool) => (fun (x2 : (@Eq.{((0) + 1)} (@Prod.{0, 0} @Nat @Bool) (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool (@shield_micro x0 x1)) (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x0))) => (@bool_ne_neg_self (@prod_snd.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x0)) (@eq_symm.{((0) + 1)} @Bool (@bool_neg (@prod_snd.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x0))) (@prod_snd.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x0)) (@eq_congr_arg.{((0) + 1), ((0) + 1)} (@Prod.{0, 0} @Nat @Bool) @Bool (@prod_snd.{0, 0} @Nat @Bool) (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool (@shield_micro x0 x1)) (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x0) x2)))))) (@And.intro (∀ (x0 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)), (∀ (x1 : @Bool), (@YunPreimage.{0, 0} (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool) @Nat (fun (x2 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)) => (@prod_fst.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x2))) (@prod_fst.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x0)) (@shield_micro x0 x1)))) (@Exists.{((0) + 1)} (@DynamicXiang.{0, 0, 0} (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool) @Nat @Bool) (fun (x0 : (@DynamicXiang.{0, 0, 0} (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool) @Nat @Bool)) => (@And (@Eq.{((0) + 1)} (∀ (x1 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)), @Nat) (@dx_proj.{0, 0, 0} (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool) @Nat @Bool x0) (fun (x1 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)) => (@prod_fst.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x1)))) (@Eq.{((0) + 1)} (∀ (x1 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)), (∀ (x2 : @Bool), (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool))) (@dx_micro_next.{0, 0, 0} (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool) @Nat @Bool x0) @shield_micro)))) (fun (x0 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)) => (fun (x1 : @Bool) => (@Eq.refl.{((0) + 1)} @Nat (@prod_fst.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x0))))) (@Exists.intro.{((0) + 1)} (@DynamicXiang.{0, 0, 0} (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool) @Nat @Bool) (fun (x0 : (@DynamicXiang.{0, 0, 0} (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool) @Nat @Bool)) => (@And (@Eq.{((0) + 1)} (∀ (x1 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)), @Nat) (@dx_proj.{0, 0, 0} (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool) @Nat @Bool x0) (fun (x1 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)) => (@prod_fst.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x1)))) (@Eq.{((0) + 1)} (∀ (x1 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)), (∀ (x2 : @Bool), (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool))) (@dx_micro_next.{0, 0, 0} (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool) @Nat @Bool x0) @shield_micro))) (@DynamicXiang.mk.{0, 0, 0} (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool) @Nat @Bool (fun (x0 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)) => (@prod_fst.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x0))) @shield_micro (fun (x0 : @Nat) => (fun (x1 : @Bool) => x0)) (fun (x0 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)) => (fun (x1 : @Bool) => (@Eq.refl.{((0) + 1)} @Nat (@prod_fst.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x0)))))) (@And.intro (@Eq.{((0) + 1)} (∀ (x0 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)), @Nat) (fun (x0 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)) => (@prod_fst.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x0))) (fun (x0 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)) => (@prod_fst.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x0)))) (@Eq.{((0) + 1)} (∀ (x0 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)), (∀ (x1 : @Bool), (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool))) @shield_micro @shield_micro) (@Eq.refl.{((0) + 1)} (∀ (x0 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)), @Nat) (fun (x0 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)) => (@prod_fst.{0, 0} @Nat @Bool (@prod_fst.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool x0)))) (@Eq.refl.{((0) + 1)} (∀ (x0 : (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool)), (∀ (x1 : @Bool), (@Prod.{0, 0} (@Prod.{0, 0} @Nat @Bool) @Bool))) @shield_micro)))))

end
end DaoliKernelV2Export

end WenCone.dynamic_shield_absorbs_fast_oscillation

namespace WenCone.micro_zi_composes_to_macro_zi
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

theorem eq_subst.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x2 x3)), (∀ (x5 : (x1 x2)), (x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (∀ (x1 : x0), (Sort 0))) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x2 x3)) => (fun (x5 : (x1 x2)) => (@Eq.rec.{0, u0} x0 x2 (fun (x6 : x0) => (fun (x7 : (@Eq.{u0} x0 x2 x6)) => (x1 x6))) x5 x3 x4)))))))

theorem eq_trans.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x1 x2)), (∀ (x5 : (@Eq.{u0} x0 x2 x3)), (@Eq.{u0} x0 x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x1 x2)) => (fun (x5 : (@Eq.{u0} x0 x2 x3)) => (@eq_subst.{u0} x0 (fun (x6 : x0) => (@Eq.{u0} x0 x1 x6)) x2 x3 x5 x4)))))))

theorem eq_congr_arg.{u0, u1} : (∀ (x0 : (Sort u0)), (∀ (x1 : (Sort u1)), (∀ (x2 : (∀ (x2 : x0), x1)), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : (@Eq.{u0} x0 x3 x4)), (@Eq.{u1} x1 (x2 x3) (x2 x4)))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (Sort u1)) => (fun (x2 : (∀ (x2 : x0), x1)) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : (@Eq.{u0} x0 x3 x4)) => (@eq_subst.{u0} x0 (fun (x6 : x0) => (@Eq.{u1} x1 (x2 x3) (x2 x6))) x3 x4 x5 (@Eq.refl.{u1} x1 (x2 x3)))))))))

theorem eq_congr_arg2.{u0, u1, u2} : (∀ (x0 : (Sort u0)), (∀ (x1 : (Sort u1)), (∀ (x2 : (Sort u2)), (∀ (x3 : (∀ (x3 : x0), (∀ (x4 : x1), x2))), (∀ (x4 : x0), (∀ (x5 : x0), (∀ (x6 : x1), (∀ (x7 : x1), (∀ (x8 : (@Eq.{u0} x0 x4 x5)), (∀ (x9 : (@Eq.{u1} x1 x6 x7)), (@Eq.{u2} x2 (x3 x4 x6) (x3 x5 x7)))))))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (Sort u1)) => (fun (x2 : (Sort u2)) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x1), x2))) => (fun (x4 : x0) => (fun (x5 : x0) => (fun (x6 : x1) => (fun (x7 : x1) => (fun (x8 : (@Eq.{u0} x0 x4 x5)) => (fun (x9 : (@Eq.{u1} x1 x6 x7)) => (@eq_trans.{u2} x2 (x3 x4 x6) (x3 x5 x6) (x3 x5 x7) (@eq_congr_arg.{u0, u2} x0 x2 (fun (x10 : x0) => (x3 x10 x6)) x4 x5 x8) (@eq_congr_arg.{u1, u2} x1 x2 (x3 x5) x6 x7 x9))))))))))))

inductive And : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | intro : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (∀ (x3 : x1), (@And x0 x1)))))

theorem and_left : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x0))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x0) (fun (x3 : x0) => (fun (x4 : x1) => x3)) x2))))

theorem and_right : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x1))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x1) (fun (x3 : x0) => (fun (x4 : x1) => x4)) x2))))

inductive Prod.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (Sort (((max u0 u1)) + 1)))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : x0), (∀ (x3 : x1), (@Prod x0 x1)))))

def prod_fst.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (@Prod.{u0, u1} x0 x1)), x0))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (@Prod.{u0, u1} x0 x1)) => (@Prod.rec.{((u0) + 1), u0, u1} x0 x1 (fun (x3 : (@Prod.{u0, u1} x0 x1)) => x0) (fun (x3 : x0) => (fun (x4 : x1) => x3)) x2))))

def prod_snd.{u0, u1} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (@Prod.{u0, u1} x0 x1)), x1))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (@Prod.{u0, u1} x0 x1)) => (@Prod.rec.{((u1) + 1), u0, u1} x0 x1 (fun (x3 : (@Prod.{u0, u1} x0 x1)) => x1) (fun (x3 : x0) => (fun (x4 : x1) => x4)) x2))))

inductive Exists.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (Sort 0))) where
  | intro : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : (x1 x2)), (@Exists x0 x1)))))

inductive OrderedScale.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (Sort ((u0) + 1))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (∀ (x2 : x0), (∀ (x3 : x0), x0))), (∀ (x3 : (∀ (x3 : x0), (∀ (x4 : x0), (Sort 0)))), (∀ (x4 : x0), (∀ (x5 : (∀ (x5 : x0), (x3 x5 x5))), (∀ (x6 : (∀ (x6 : x0), (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : (x3 x6 x7)), (∀ (x10 : (x3 x7 x8)), (x3 x6 x8))))))), (∀ (x7 : (∀ (x7 : x0), (@Eq.{((u0) + 1)} x0 (x2 x1 x7) x7))), (∀ (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x2 x8 x1) x8))), (∀ (x9 : (∀ (x9 : x0), (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : (x3 x9 x10)), (∀ (x14 : (x3 x11 x12)), (x3 (x2 x9 x11) (x2 x10 x12))))))))), (@OrderedScale x0)))))))))))

def scale_zero.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), x0)) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{((u0) + 1), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => x0) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x2))))))))) x1)))

def scale_add.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), x0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{((u0) + 1), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => (∀ (x3 : x0), (∀ (x4 : x0), x0))) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x3))))))))) x1)))

def scale_le.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{(imax ((u0) + 1) (max ((u0) + 1) ((0) + 1))), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => (∀ (x3 : x0), (∀ (x4 : x0), (Sort 0)))) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x4))))))))) x1)))

def scale_unit_one.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), x0)) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (@OrderedScale.rec.{((u0) + 1), u0} x0 (fun (x2 : (@OrderedScale.{u0} x0)) => x0) (fun (x2 : x0) => (fun (x3 : (∀ (x3 : x0), (∀ (x4 : x0), x0))) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), (Sort 0)))) => (fun (x5 : x0) => (fun (x6 : (∀ (x6 : x0), (x4 x6 x6))) => (fun (x7 : (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (x4 x7 x8)), (∀ (x11 : (x4 x8 x9)), (x4 x7 x9))))))) => (fun (x8 : (∀ (x8 : x0), (@Eq.{((u0) + 1)} x0 (x3 x2 x8) x8))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x3 x9 x2) x9))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : (x4 x10 x11)), (∀ (x15 : (x4 x12 x13)), (x4 (x3 x10 x12) (x3 x11 x13))))))))) => x5))))))))) x1)))

theorem scale_le_refl.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (@scale_le.{u0} x0 x1 x2 x2)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (fun (x2 : x0) => (@OrderedScale.rec.{0, u0} x0 (fun (x3 : (@OrderedScale.{u0} x0)) => (@scale_le.{u0} x0 x3 x2 x2)) (fun (x3 : x0) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), x0))) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x0), (Sort 0)))) => (fun (x6 : x0) => (fun (x7 : (∀ (x7 : x0), (x5 x7 x7))) => (fun (x8 : (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : x0), (∀ (x11 : (x5 x8 x9)), (∀ (x12 : (x5 x9 x10)), (x5 x8 x10))))))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x4 x3 x9) x9))) => (fun (x10 : (∀ (x10 : x0), (@Eq.{((u0) + 1)} x0 (x4 x10 x3) x10))) => (fun (x11 : (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : x0), (∀ (x15 : (x5 x11 x12)), (∀ (x16 : (x5 x13 x14)), (x5 (x4 x11 x13) (x4 x12 x14))))))))) => (x7 x2)))))))))) x1))))

theorem scale_le_trans.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : (@scale_le.{u0} x0 x1 x2 x3)), (∀ (x6 : (@scale_le.{u0} x0 x1 x3 x4)), (@scale_le.{u0} x0 x1 x2 x4)))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : (@scale_le.{u0} x0 x1 x2 x3)) => (fun (x6 : (@scale_le.{u0} x0 x1 x3 x4)) => (@OrderedScale.rec.{0, u0} x0 (fun (x7 : (@OrderedScale.{u0} x0)) => (∀ (x8 : (@scale_le.{u0} x0 x7 x2 x3)), (∀ (x9 : (@scale_le.{u0} x0 x7 x3 x4)), (@scale_le.{u0} x0 x7 x2 x4)))) (fun (x7 : x0) => (fun (x8 : (∀ (x8 : x0), (∀ (x9 : x0), x0))) => (fun (x9 : (∀ (x9 : x0), (∀ (x10 : x0), (Sort 0)))) => (fun (x10 : x0) => (fun (x11 : (∀ (x11 : x0), (x9 x11 x11))) => (fun (x12 : (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : x0), (∀ (x15 : (x9 x12 x13)), (∀ (x16 : (x9 x13 x14)), (x9 x12 x14))))))) => (fun (x13 : (∀ (x13 : x0), (@Eq.{((u0) + 1)} x0 (x8 x7 x13) x13))) => (fun (x14 : (∀ (x14 : x0), (@Eq.{((u0) + 1)} x0 (x8 x14 x7) x14))) => (fun (x15 : (∀ (x15 : x0), (∀ (x16 : x0), (∀ (x17 : x0), (∀ (x18 : x0), (∀ (x19 : (x9 x15 x16)), (∀ (x20 : (x9 x17 x18)), (x9 (x8 x15 x17) (x8 x16 x18))))))))) => (x12 x2 x3 x4)))))))))) x1 x5 x6))))))))

theorem scale_add_le_add.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : x0), (∀ (x6 : (@scale_le.{u0} x0 x1 x2 x3)), (∀ (x7 : (@scale_le.{u0} x0 x1 x4 x5)), (@scale_le.{u0} x0 x1 (@scale_add.{u0} x0 x1 x2 x4) (@scale_add.{u0} x0 x1 x3 x5)))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : x0) => (fun (x6 : (@scale_le.{u0} x0 x1 x2 x3)) => (fun (x7 : (@scale_le.{u0} x0 x1 x4 x5)) => (@OrderedScale.rec.{0, u0} x0 (fun (x8 : (@OrderedScale.{u0} x0)) => (∀ (x9 : (@scale_le.{u0} x0 x8 x2 x3)), (∀ (x10 : (@scale_le.{u0} x0 x8 x4 x5)), (@scale_le.{u0} x0 x8 (@scale_add.{u0} x0 x8 x2 x4) (@scale_add.{u0} x0 x8 x3 x5))))) (fun (x8 : x0) => (fun (x9 : (∀ (x9 : x0), (∀ (x10 : x0), x0))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x0), (Sort 0)))) => (fun (x11 : x0) => (fun (x12 : (∀ (x12 : x0), (x10 x12 x12))) => (fun (x13 : (∀ (x13 : x0), (∀ (x14 : x0), (∀ (x15 : x0), (∀ (x16 : (x10 x13 x14)), (∀ (x17 : (x10 x14 x15)), (x10 x13 x15))))))) => (fun (x14 : (∀ (x14 : x0), (@Eq.{((u0) + 1)} x0 (x9 x8 x14) x14))) => (fun (x15 : (∀ (x15 : x0), (@Eq.{((u0) + 1)} x0 (x9 x15 x8) x15))) => (fun (x16 : (∀ (x16 : x0), (∀ (x17 : x0), (∀ (x18 : x0), (∀ (x19 : x0), (∀ (x20 : (x10 x16 x17)), (∀ (x21 : (x10 x18 x19)), (x10 (x9 x16 x18) (x9 x17 x19))))))))) => (x16 x2 x3 x4 x5)))))))))) x1 x6 x7)))))))))

inductive ScaleUnit.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (Sort (((max u0 (max u1 (max u2 u3)))) + 1)))))) where
  | mk : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (∀ (x4 : x0), x1)), (∀ (x5 : (∀ (x5 : x0), (∀ (x6 : x2), (∀ (x7 : x0), (Sort 0))))), (∀ (x6 : (@OrderedScale.{u3} x3)), (∀ (x7 : (∀ (x7 : x0), x3)), (∀ (x8 : (∀ (x8 : x0), (∀ (x9 : x2), x3))), (∀ (x9 : (∀ (x9 : x0), (∀ (x10 : x2), x3))), (∀ (x10 : x3), (∀ (x11 : (∀ (x11 : x0), (Sort 0))), (∀ (x12 : (∀ (x12 : x0), (∀ (x13 : (x11 x12)), (@scale_le.{u3} x3 x6 x10 (x7 x12))))), (∀ (x13 : (∀ (x13 : x0), (∀ (x14 : x2), (∀ (x15 : x0), (∀ (x16 : (x5 x13 x14 x15)), (@scale_le.{u3} x3 x6 (@scale_add.{u3} x3 x6 (x7 x15) (x9 x13 x14)) (@scale_add.{u3} x3 x6 (x7 x13) (x8 x13 x14)))))))), (@ScaleUnit x0 x1 x2 x3)))))))))))))))

def zi_horizon.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)), (∀ (x5 : x0), x1)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (Sort ((u3) + 1))) => (fun (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (@ScaleUnit.rec.{(max ((u0) + 1) ((u1) + 1)), u0, u1, u2, u3} x0 x1 x2 x3 (fun (x5 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (∀ (x6 : x0), x1)) (fun (x5 : (∀ (x5 : x0), x1)) => (fun (x6 : (∀ (x6 : x0), (∀ (x7 : x2), (∀ (x8 : x0), (Sort 0))))) => (fun (x7 : (@OrderedScale.{u3} x3)) => (fun (x8 : (∀ (x8 : x0), x3)) => (fun (x9 : (∀ (x9 : x0), (∀ (x10 : x2), x3))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x2), x3))) => (fun (x11 : x3) => (fun (x12 : (∀ (x12 : x0), (Sort 0))) => (fun (x13 : (∀ (x13 : x0), (∀ (x14 : (x12 x13)), (@scale_le.{u3} x3 x7 x11 (x8 x13))))) => (fun (x14 : (∀ (x14 : x0), (∀ (x15 : x2), (∀ (x16 : x0), (∀ (x17 : (x6 x14 x15 x16)), (@scale_le.{u3} x3 x7 (@scale_add.{u3} x3 x7 (x8 x16) (x10 x14 x15)) (@scale_add.{u3} x3 x7 (x8 x14) (x9 x14 x15)))))))) => x5)))))))))) x4))))))

theorem scale_zero_add.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (@Eq.{((u0) + 1)} x0 (@scale_add.{u0} x0 x1 (@scale_zero.{u0} x0 x1) x2) x2)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (fun (x2 : x0) => (@OrderedScale.rec.{0, u0} x0 (fun (x3 : (@OrderedScale.{u0} x0)) => (@Eq.{((u0) + 1)} x0 (@scale_add.{u0} x0 x3 (@scale_zero.{u0} x0 x3) x2) x2)) (fun (x3 : x0) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), x0))) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x0), (Sort 0)))) => (fun (x6 : x0) => (fun (x7 : (∀ (x7 : x0), (x5 x7 x7))) => (fun (x8 : (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : x0), (∀ (x11 : (x5 x8 x9)), (∀ (x12 : (x5 x9 x10)), (x5 x8 x10))))))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x4 x3 x9) x9))) => (fun (x10 : (∀ (x10 : x0), (@Eq.{((u0) + 1)} x0 (x4 x10 x3) x10))) => (fun (x11 : (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : x0), (∀ (x15 : (x5 x11 x12)), (∀ (x16 : (x5 x13 x14)), (x5 (x4 x11 x13) (x4 x12 x14))))))))) => (x9 x2)))))))))) x1))))

theorem scale_add_zero.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (@OrderedScale.{u0} x0)), (∀ (x2 : x0), (@Eq.{((u0) + 1)} x0 (@scale_add.{u0} x0 x1 x2 (@scale_zero.{u0} x0 x1)) x2)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (@OrderedScale.{u0} x0)) => (fun (x2 : x0) => (@OrderedScale.rec.{0, u0} x0 (fun (x3 : (@OrderedScale.{u0} x0)) => (@Eq.{((u0) + 1)} x0 (@scale_add.{u0} x0 x3 x2 (@scale_zero.{u0} x0 x3)) x2)) (fun (x3 : x0) => (fun (x4 : (∀ (x4 : x0), (∀ (x5 : x0), x0))) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x0), (Sort 0)))) => (fun (x6 : x0) => (fun (x7 : (∀ (x7 : x0), (x5 x7 x7))) => (fun (x8 : (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : x0), (∀ (x11 : (x5 x8 x9)), (∀ (x12 : (x5 x9 x10)), (x5 x8 x10))))))) => (fun (x9 : (∀ (x9 : x0), (@Eq.{((u0) + 1)} x0 (x4 x3 x9) x9))) => (fun (x10 : (∀ (x10 : x0), (@Eq.{((u0) + 1)} x0 (x4 x10 x3) x10))) => (fun (x11 : (∀ (x11 : x0), (∀ (x12 : x0), (∀ (x13 : x0), (∀ (x14 : x0), (∀ (x15 : (x5 x11 x12)), (∀ (x16 : (x5 x13 x14)), (x5 (x4 x11 x13) (x4 x12 x14))))))))) => (x10 x2)))))))))) x1))))

def scale_prod.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u0) + 1))), (∀ (x2 : (@OrderedScale.{u0} x0)), (∀ (x3 : (@OrderedScale.{u0} x1)), (@OrderedScale.{(max u0 u0)} (@Prod.{u0, u0} x0 x1)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u0) + 1))) => (fun (x2 : (@OrderedScale.{u0} x0)) => (fun (x3 : (@OrderedScale.{u0} x1)) => (@OrderedScale.mk.{(max u0 u0)} (@Prod.{u0, u0} x0 x1) (@Prod.mk.{u0, u0} x0 x1 (@scale_zero.{u0} x0 x2) (@scale_zero.{u0} x1 x3)) (fun (x4 : (@Prod.{u0, u0} x0 x1)) => (fun (x5 : (@Prod.{u0, u0} x0 x1)) => (@Prod.mk.{u0, u0} x0 x1 (@scale_add.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x4) (@prod_fst.{u0, u0} x0 x1 x5)) (@scale_add.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x4) (@prod_snd.{u0, u0} x0 x1 x5))))) (fun (x4 : (@Prod.{u0, u0} x0 x1)) => (fun (x5 : (@Prod.{u0, u0} x0 x1)) => (@And (@scale_le.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x4) (@prod_fst.{u0, u0} x0 x1 x5)) (@scale_le.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x4) (@prod_snd.{u0, u0} x0 x1 x5))))) (@Prod.mk.{u0, u0} x0 x1 (@scale_unit_one.{u0} x0 x2) (@scale_unit_one.{u0} x1 x3)) (fun (x4 : (@Prod.{u0, u0} x0 x1)) => (@And.intro (@scale_le.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x4) (@prod_fst.{u0, u0} x0 x1 x4)) (@scale_le.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x4) (@prod_snd.{u0, u0} x0 x1 x4)) (@scale_le_refl.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x4)) (@scale_le_refl.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x4)))) (fun (x4 : (@Prod.{u0, u0} x0 x1)) => (fun (x5 : (@Prod.{u0, u0} x0 x1)) => (fun (x6 : (@Prod.{u0, u0} x0 x1)) => (fun (x7 : (@And (@scale_le.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x4) (@prod_fst.{u0, u0} x0 x1 x5)) (@scale_le.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x4) (@prod_snd.{u0, u0} x0 x1 x5)))) => (fun (x8 : (@And (@scale_le.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x5) (@prod_fst.{u0, u0} x0 x1 x6)) (@scale_le.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x5) (@prod_snd.{u0, u0} x0 x1 x6)))) => (@And.intro (@scale_le.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x4) (@prod_fst.{u0, u0} x0 x1 x6)) (@scale_le.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x4) (@prod_snd.{u0, u0} x0 x1 x6)) (@scale_le_trans.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x4) (@prod_fst.{u0, u0} x0 x1 x5) (@prod_fst.{u0, u0} x0 x1 x6) (@and_left (@scale_le.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x4) (@prod_fst.{u0, u0} x0 x1 x5)) (@scale_le.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x4) (@prod_snd.{u0, u0} x0 x1 x5)) x7) (@and_left (@scale_le.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x5) (@prod_fst.{u0, u0} x0 x1 x6)) (@scale_le.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x5) (@prod_snd.{u0, u0} x0 x1 x6)) x8)) (@scale_le_trans.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x4) (@prod_snd.{u0, u0} x0 x1 x5) (@prod_snd.{u0, u0} x0 x1 x6) (@and_right (@scale_le.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x4) (@prod_fst.{u0, u0} x0 x1 x5)) (@scale_le.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x4) (@prod_snd.{u0, u0} x0 x1 x5)) x7) (@and_right (@scale_le.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x5) (@prod_fst.{u0, u0} x0 x1 x6)) (@scale_le.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x5) (@prod_snd.{u0, u0} x0 x1 x6)) x8)))))))) (fun (x4 : (@Prod.{u0, u0} x0 x1)) => (@Prod.rec.{0, u0, u0} x0 x1 (fun (x5 : (@Prod.{u0, u0} x0 x1)) => (@Eq.{(((max u0 u0)) + 1)} (@Prod.{u0, u0} x0 x1) (@Prod.mk.{u0, u0} x0 x1 (@scale_add.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 (@Prod.mk.{u0, u0} x0 x1 (@scale_zero.{u0} x0 x2) (@scale_zero.{u0} x1 x3))) (@prod_fst.{u0, u0} x0 x1 x5)) (@scale_add.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 (@Prod.mk.{u0, u0} x0 x1 (@scale_zero.{u0} x0 x2) (@scale_zero.{u0} x1 x3))) (@prod_snd.{u0, u0} x0 x1 x5))) x5)) (fun (x5 : x0) => (fun (x6 : x1) => (@eq_congr_arg2.{((u0) + 1), ((u0) + 1), (((max u0 u0)) + 1)} x0 x1 (@Prod.{u0, u0} x0 x1) (@Prod.mk.{u0, u0} x0 x1) (@scale_add.{u0} x0 x2 (@scale_zero.{u0} x0 x2) x5) x5 (@scale_add.{u0} x1 x3 (@scale_zero.{u0} x1 x3) x6) x6 (@scale_zero_add.{u0} x0 x2 x5) (@scale_zero_add.{u0} x1 x3 x6)))) x4)) (fun (x4 : (@Prod.{u0, u0} x0 x1)) => (@Prod.rec.{0, u0, u0} x0 x1 (fun (x5 : (@Prod.{u0, u0} x0 x1)) => (@Eq.{(((max u0 u0)) + 1)} (@Prod.{u0, u0} x0 x1) (@Prod.mk.{u0, u0} x0 x1 (@scale_add.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x5) (@prod_fst.{u0, u0} x0 x1 (@Prod.mk.{u0, u0} x0 x1 (@scale_zero.{u0} x0 x2) (@scale_zero.{u0} x1 x3)))) (@scale_add.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x5) (@prod_snd.{u0, u0} x0 x1 (@Prod.mk.{u0, u0} x0 x1 (@scale_zero.{u0} x0 x2) (@scale_zero.{u0} x1 x3))))) x5)) (fun (x5 : x0) => (fun (x6 : x1) => (@eq_congr_arg2.{((u0) + 1), ((u0) + 1), (((max u0 u0)) + 1)} x0 x1 (@Prod.{u0, u0} x0 x1) (@Prod.mk.{u0, u0} x0 x1) (@scale_add.{u0} x0 x2 x5 (@scale_zero.{u0} x0 x2)) x5 (@scale_add.{u0} x1 x3 x6 (@scale_zero.{u0} x1 x3)) x6 (@scale_add_zero.{u0} x0 x2 x5) (@scale_add_zero.{u0} x1 x3 x6)))) x4)) (fun (x4 : (@Prod.{u0, u0} x0 x1)) => (fun (x5 : (@Prod.{u0, u0} x0 x1)) => (fun (x6 : (@Prod.{u0, u0} x0 x1)) => (fun (x7 : (@Prod.{u0, u0} x0 x1)) => (fun (x8 : (@And (@scale_le.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x4) (@prod_fst.{u0, u0} x0 x1 x5)) (@scale_le.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x4) (@prod_snd.{u0, u0} x0 x1 x5)))) => (fun (x9 : (@And (@scale_le.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x6) (@prod_fst.{u0, u0} x0 x1 x7)) (@scale_le.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x6) (@prod_snd.{u0, u0} x0 x1 x7)))) => (@And.intro (@scale_le.{u0} x0 x2 (@scale_add.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x4) (@prod_fst.{u0, u0} x0 x1 x6)) (@scale_add.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x5) (@prod_fst.{u0, u0} x0 x1 x7))) (@scale_le.{u0} x1 x3 (@scale_add.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x4) (@prod_snd.{u0, u0} x0 x1 x6)) (@scale_add.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x5) (@prod_snd.{u0, u0} x0 x1 x7))) (@scale_add_le_add.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x4) (@prod_fst.{u0, u0} x0 x1 x5) (@prod_fst.{u0, u0} x0 x1 x6) (@prod_fst.{u0, u0} x0 x1 x7) (@and_left (@scale_le.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x4) (@prod_fst.{u0, u0} x0 x1 x5)) (@scale_le.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x4) (@prod_snd.{u0, u0} x0 x1 x5)) x8) (@and_left (@scale_le.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x6) (@prod_fst.{u0, u0} x0 x1 x7)) (@scale_le.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x6) (@prod_snd.{u0, u0} x0 x1 x7)) x9)) (@scale_add_le_add.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x4) (@prod_snd.{u0, u0} x0 x1 x5) (@prod_snd.{u0, u0} x0 x1 x6) (@prod_snd.{u0, u0} x0 x1 x7) (@and_right (@scale_le.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x4) (@prod_fst.{u0, u0} x0 x1 x5)) (@scale_le.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x4) (@prod_snd.{u0, u0} x0 x1 x5)) x8) (@and_right (@scale_le.{u0} x0 x2 (@prod_fst.{u0, u0} x0 x1 x6) (@prod_fst.{u0, u0} x0 x1 x7)) (@scale_le.{u0} x1 x3 (@prod_snd.{u0, u0} x0 x1 x6) (@prod_snd.{u0, u0} x0 x1 x7)) x9))))))))))))))

def zi_storage.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)), (∀ (x5 : x0), x3)))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (Sort ((u3) + 1))) => (fun (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (@ScaleUnit.rec.{(max ((u0) + 1) ((u3) + 1)), u0, u1, u2, u3} x0 x1 x2 x3 (fun (x5 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (∀ (x6 : x0), x3)) (fun (x5 : (∀ (x5 : x0), x1)) => (fun (x6 : (∀ (x6 : x0), (∀ (x7 : x2), (∀ (x8 : x0), (Sort 0))))) => (fun (x7 : (@OrderedScale.{u3} x3)) => (fun (x8 : (∀ (x8 : x0), x3)) => (fun (x9 : (∀ (x9 : x0), (∀ (x10 : x2), x3))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x2), x3))) => (fun (x11 : x3) => (fun (x12 : (∀ (x12 : x0), (Sort 0))) => (fun (x13 : (∀ (x13 : x0), (∀ (x14 : (x12 x13)), (@scale_le.{u3} x3 x7 x11 (x8 x13))))) => (fun (x14 : (∀ (x14 : x0), (∀ (x15 : x2), (∀ (x16 : x0), (∀ (x17 : (x6 x14 x15 x16)), (@scale_le.{u3} x3 x7 (@scale_add.{u3} x3 x7 (x8 x16) (x10 x14 x15)) (@scale_add.{u3} x3 x7 (x8 x14) (x9 x14 x15)))))))) => x8)))))))))) x4))))))

def zi_guard.{u0, u1, u2, u3} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (Sort ((u3) + 1))), (∀ (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)), (∀ (x5 : x0), (Sort 0))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (Sort ((u3) + 1))) => (fun (x4 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (@ScaleUnit.rec.{(max ((u0) + 1) ((0) + 1)), u0, u1, u2, u3} x0 x1 x2 x3 (fun (x5 : (@ScaleUnit.{u0, u1, u2, u3} x0 x1 x2 x3)) => (∀ (x6 : x0), (Sort 0))) (fun (x5 : (∀ (x5 : x0), x1)) => (fun (x6 : (∀ (x6 : x0), (∀ (x7 : x2), (∀ (x8 : x0), (Sort 0))))) => (fun (x7 : (@OrderedScale.{u3} x3)) => (fun (x8 : (∀ (x8 : x0), x3)) => (fun (x9 : (∀ (x9 : x0), (∀ (x10 : x2), x3))) => (fun (x10 : (∀ (x10 : x0), (∀ (x11 : x2), x3))) => (fun (x11 : x3) => (fun (x12 : (∀ (x12 : x0), (Sort 0))) => (fun (x13 : (∀ (x13 : x0), (∀ (x14 : (x12 x13)), (@scale_le.{u3} x3 x7 x11 (x8 x13))))) => (fun (x14 : (∀ (x14 : x0), (∀ (x15 : x2), (∀ (x16 : x0), (∀ (x17 : (x6 x14 x15 x16)), (@scale_le.{u3} x3 x7 (@scale_add.{u3} x3 x7 (x8 x16) (x10 x14 x15)) (@scale_add.{u3} x3 x7 (x8 x14) (x9 x14 x15)))))))) => x12)))))))))) x4))))))

theorem micro_zi_composes_to_macro_zi.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u0) + 1))), (∀ (x2 : (Sort ((u0) + 1))), (∀ (x3 : (Sort ((u0) + 1))), (∀ (x4 : (Sort ((u0) + 1))), (∀ (x5 : (Sort ((u0) + 1))), (∀ (x6 : (Sort ((u0) + 1))), (∀ (x7 : (Sort ((u0) + 1))), (∀ (x8 : (@ScaleUnit.{u0, u0, u0, u0} x0 x1 x2 x3)), (∀ (x9 : (@ScaleUnit.{u0, u0, u0, u0} x4 x5 x6 x7)), (@Exists.{(((max (max u0 u0) (max (max u0 u0) (max (max u0 u0) (max u0 u0))))) + 1)} (@ScaleUnit.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7)) (fun (x10 : (@ScaleUnit.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7))) => (@And (@Eq.{(((max u0 u0)) + 1)} (∀ (x11 : (@Prod.{u0, u0} x0 x4)), (@Prod.{u0, u0} x1 x5)) (@zi_horizon.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7) x10) (fun (x11 : (@Prod.{u0, u0} x0 x4)) => (@Prod.mk.{u0, u0} x1 x5 (@zi_horizon.{u0, u0, u0, u0} x0 x1 x2 x3 x8 (@prod_fst.{u0, u0} x0 x4 x11)) (@zi_horizon.{u0, u0, u0, u0} x4 x5 x6 x7 x9 (@prod_snd.{u0, u0} x0 x4 x11))))) (@And (@Eq.{(((max u0 u0)) + 1)} (∀ (x11 : (@Prod.{u0, u0} x0 x4)), (@Prod.{u0, u0} x3 x7)) (@zi_storage.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7) x10) (fun (x11 : (@Prod.{u0, u0} x0 x4)) => (@Prod.mk.{u0, u0} x3 x7 (@zi_storage.{u0, u0, u0, u0} x0 x1 x2 x3 x8 (@prod_fst.{u0, u0} x0 x4 x11)) (@zi_storage.{u0, u0, u0, u0} x4 x5 x6 x7 x9 (@prod_snd.{u0, u0} x0 x4 x11))))) (@Eq.{(((max u0 u0)) + 1)} (∀ (x11 : (@Prod.{u0, u0} x0 x4)), (Sort 0)) (@zi_guard.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7) x10) (fun (x11 : (@Prod.{u0, u0} x0 x4)) => (@And (@zi_guard.{u0, u0, u0, u0} x0 x1 x2 x3 x8 (@prod_fst.{u0, u0} x0 x4 x11)) (@zi_guard.{u0, u0, u0, u0} x4 x5 x6 x7 x9 (@prod_snd.{u0, u0} x0 x4 x11))))))))))))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u0) + 1))) => (fun (x2 : (Sort ((u0) + 1))) => (fun (x3 : (Sort ((u0) + 1))) => (fun (x4 : (Sort ((u0) + 1))) => (fun (x5 : (Sort ((u0) + 1))) => (fun (x6 : (Sort ((u0) + 1))) => (fun (x7 : (Sort ((u0) + 1))) => (fun (x8 : (@ScaleUnit.{u0, u0, u0, u0} x0 x1 x2 x3)) => (fun (x9 : (@ScaleUnit.{u0, u0, u0, u0} x4 x5 x6 x7)) => (@ScaleUnit.rec.{0, u0, u0, u0, u0} x0 x1 x2 x3 (fun (x10 : (@ScaleUnit.{u0, u0, u0, u0} x0 x1 x2 x3)) => (@Exists.{(((max (max u0 u0) (max (max u0 u0) (max (max u0 u0) (max u0 u0))))) + 1)} (@ScaleUnit.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7)) (fun (x11 : (@ScaleUnit.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7))) => (@And (@Eq.{(((max u0 u0)) + 1)} (∀ (x12 : (@Prod.{u0, u0} x0 x4)), (@Prod.{u0, u0} x1 x5)) (@zi_horizon.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7) x11) (fun (x12 : (@Prod.{u0, u0} x0 x4)) => (@Prod.mk.{u0, u0} x1 x5 (@zi_horizon.{u0, u0, u0, u0} x0 x1 x2 x3 x10 (@prod_fst.{u0, u0} x0 x4 x12)) (@zi_horizon.{u0, u0, u0, u0} x4 x5 x6 x7 x9 (@prod_snd.{u0, u0} x0 x4 x12))))) (@And (@Eq.{(((max u0 u0)) + 1)} (∀ (x12 : (@Prod.{u0, u0} x0 x4)), (@Prod.{u0, u0} x3 x7)) (@zi_storage.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7) x11) (fun (x12 : (@Prod.{u0, u0} x0 x4)) => (@Prod.mk.{u0, u0} x3 x7 (@zi_storage.{u0, u0, u0, u0} x0 x1 x2 x3 x10 (@prod_fst.{u0, u0} x0 x4 x12)) (@zi_storage.{u0, u0, u0, u0} x4 x5 x6 x7 x9 (@prod_snd.{u0, u0} x0 x4 x12))))) (@Eq.{(((max u0 u0)) + 1)} (∀ (x12 : (@Prod.{u0, u0} x0 x4)), (Sort 0)) (@zi_guard.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7) x11) (fun (x12 : (@Prod.{u0, u0} x0 x4)) => (@And (@zi_guard.{u0, u0, u0, u0} x0 x1 x2 x3 x10 (@prod_fst.{u0, u0} x0 x4 x12)) (@zi_guard.{u0, u0, u0, u0} x4 x5 x6 x7 x9 (@prod_snd.{u0, u0} x0 x4 x12)))))))))) (fun (x10 : (∀ (x10 : x0), x1)) => (fun (x11 : (∀ (x11 : x0), (∀ (x12 : x2), (∀ (x13 : x0), (Sort 0))))) => (fun (x12 : (@OrderedScale.{u0} x3)) => (fun (x13 : (∀ (x13 : x0), x3)) => (fun (x14 : (∀ (x14 : x0), (∀ (x15 : x2), x3))) => (fun (x15 : (∀ (x15 : x0), (∀ (x16 : x2), x3))) => (fun (x16 : x3) => (fun (x17 : (∀ (x17 : x0), (Sort 0))) => (fun (x18 : (∀ (x18 : x0), (∀ (x19 : (x17 x18)), (@scale_le.{u0} x3 x12 x16 (x13 x18))))) => (fun (x19 : (∀ (x19 : x0), (∀ (x20 : x2), (∀ (x21 : x0), (∀ (x22 : (x11 x19 x20 x21)), (@scale_le.{u0} x3 x12 (@scale_add.{u0} x3 x12 (x13 x21) (x15 x19 x20)) (@scale_add.{u0} x3 x12 (x13 x19) (x14 x19 x20)))))))) => (@ScaleUnit.rec.{0, u0, u0, u0, u0} x4 x5 x6 x7 (fun (x20 : (@ScaleUnit.{u0, u0, u0, u0} x4 x5 x6 x7)) => (@Exists.{(((max (max u0 u0) (max (max u0 u0) (max (max u0 u0) (max u0 u0))))) + 1)} (@ScaleUnit.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7)) (fun (x21 : (@ScaleUnit.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7))) => (@And (@Eq.{(((max u0 u0)) + 1)} (∀ (x22 : (@Prod.{u0, u0} x0 x4)), (@Prod.{u0, u0} x1 x5)) (@zi_horizon.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7) x21) (fun (x22 : (@Prod.{u0, u0} x0 x4)) => (@Prod.mk.{u0, u0} x1 x5 (x10 (@prod_fst.{u0, u0} x0 x4 x22)) (@zi_horizon.{u0, u0, u0, u0} x4 x5 x6 x7 x20 (@prod_snd.{u0, u0} x0 x4 x22))))) (@And (@Eq.{(((max u0 u0)) + 1)} (∀ (x22 : (@Prod.{u0, u0} x0 x4)), (@Prod.{u0, u0} x3 x7)) (@zi_storage.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7) x21) (fun (x22 : (@Prod.{u0, u0} x0 x4)) => (@Prod.mk.{u0, u0} x3 x7 (x13 (@prod_fst.{u0, u0} x0 x4 x22)) (@zi_storage.{u0, u0, u0, u0} x4 x5 x6 x7 x20 (@prod_snd.{u0, u0} x0 x4 x22))))) (@Eq.{(((max u0 u0)) + 1)} (∀ (x22 : (@Prod.{u0, u0} x0 x4)), (Sort 0)) (@zi_guard.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7) x21) (fun (x22 : (@Prod.{u0, u0} x0 x4)) => (@And (x17 (@prod_fst.{u0, u0} x0 x4 x22)) (@zi_guard.{u0, u0, u0, u0} x4 x5 x6 x7 x20 (@prod_snd.{u0, u0} x0 x4 x22)))))))))) (fun (x20 : (∀ (x20 : x4), x5)) => (fun (x21 : (∀ (x21 : x4), (∀ (x22 : x6), (∀ (x23 : x4), (Sort 0))))) => (fun (x22 : (@OrderedScale.{u0} x7)) => (fun (x23 : (∀ (x23 : x4), x7)) => (fun (x24 : (∀ (x24 : x4), (∀ (x25 : x6), x7))) => (fun (x25 : (∀ (x25 : x4), (∀ (x26 : x6), x7))) => (fun (x26 : x7) => (fun (x27 : (∀ (x27 : x4), (Sort 0))) => (fun (x28 : (∀ (x28 : x4), (∀ (x29 : (x27 x28)), (@scale_le.{u0} x7 x22 x26 (x23 x28))))) => (fun (x29 : (∀ (x29 : x4), (∀ (x30 : x6), (∀ (x31 : x4), (∀ (x32 : (x21 x29 x30 x31)), (@scale_le.{u0} x7 x22 (@scale_add.{u0} x7 x22 (x23 x31) (x25 x29 x30)) (@scale_add.{u0} x7 x22 (x23 x29) (x24 x29 x30)))))))) => (@Exists.intro.{(((max (max u0 u0) (max (max u0 u0) (max (max u0 u0) (max u0 u0))))) + 1)} (@ScaleUnit.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7)) (fun (x30 : (@ScaleUnit.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7))) => (@And (@Eq.{(((max u0 u0)) + 1)} (∀ (x31 : (@Prod.{u0, u0} x0 x4)), (@Prod.{u0, u0} x1 x5)) (@zi_horizon.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7) x30) (fun (x31 : (@Prod.{u0, u0} x0 x4)) => (@Prod.mk.{u0, u0} x1 x5 (x10 (@prod_fst.{u0, u0} x0 x4 x31)) (x20 (@prod_snd.{u0, u0} x0 x4 x31))))) (@And (@Eq.{(((max u0 u0)) + 1)} (∀ (x31 : (@Prod.{u0, u0} x0 x4)), (@Prod.{u0, u0} x3 x7)) (@zi_storage.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7) x30) (fun (x31 : (@Prod.{u0, u0} x0 x4)) => (@Prod.mk.{u0, u0} x3 x7 (x13 (@prod_fst.{u0, u0} x0 x4 x31)) (x23 (@prod_snd.{u0, u0} x0 x4 x31))))) (@Eq.{(((max u0 u0)) + 1)} (∀ (x31 : (@Prod.{u0, u0} x0 x4)), (Sort 0)) (@zi_guard.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7) x30) (fun (x31 : (@Prod.{u0, u0} x0 x4)) => (@And (x17 (@prod_fst.{u0, u0} x0 x4 x31)) (x27 (@prod_snd.{u0, u0} x0 x4 x31)))))))) (@ScaleUnit.mk.{(max u0 u0), (max u0 u0), (max u0 u0), (max u0 u0)} (@Prod.{u0, u0} x0 x4) (@Prod.{u0, u0} x1 x5) (@Prod.{u0, u0} x2 x6) (@Prod.{u0, u0} x3 x7) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (@Prod.mk.{u0, u0} x1 x5 (x10 (@prod_fst.{u0, u0} x0 x4 x30)) (x20 (@prod_snd.{u0, u0} x0 x4 x30)))) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (fun (x31 : (@Prod.{u0, u0} x2 x6)) => (fun (x32 : (@Prod.{u0, u0} x0 x4)) => (@And (x11 (@prod_fst.{u0, u0} x0 x4 x30) (@prod_fst.{u0, u0} x2 x6 x31) (@prod_fst.{u0, u0} x0 x4 x32)) (x21 (@prod_snd.{u0, u0} x0 x4 x30) (@prod_snd.{u0, u0} x2 x6 x31) (@prod_snd.{u0, u0} x0 x4 x32)))))) (@scale_prod.{u0} x3 x7 x12 x22) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (@Prod.mk.{u0, u0} x3 x7 (x13 (@prod_fst.{u0, u0} x0 x4 x30)) (x23 (@prod_snd.{u0, u0} x0 x4 x30)))) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (fun (x31 : (@Prod.{u0, u0} x2 x6)) => (@Prod.mk.{u0, u0} x3 x7 (x14 (@prod_fst.{u0, u0} x0 x4 x30) (@prod_fst.{u0, u0} x2 x6 x31)) (x24 (@prod_snd.{u0, u0} x0 x4 x30) (@prod_snd.{u0, u0} x2 x6 x31))))) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (fun (x31 : (@Prod.{u0, u0} x2 x6)) => (@Prod.mk.{u0, u0} x3 x7 (x15 (@prod_fst.{u0, u0} x0 x4 x30) (@prod_fst.{u0, u0} x2 x6 x31)) (x25 (@prod_snd.{u0, u0} x0 x4 x30) (@prod_snd.{u0, u0} x2 x6 x31))))) (@Prod.mk.{u0, u0} x3 x7 x16 x26) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (@And (x17 (@prod_fst.{u0, u0} x0 x4 x30)) (x27 (@prod_snd.{u0, u0} x0 x4 x30)))) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (fun (x31 : (@And (x17 (@prod_fst.{u0, u0} x0 x4 x30)) (x27 (@prod_snd.{u0, u0} x0 x4 x30)))) => (@And.intro (@scale_le.{u0} x3 x12 x16 (x13 (@prod_fst.{u0, u0} x0 x4 x30))) (@scale_le.{u0} x7 x22 x26 (x23 (@prod_snd.{u0, u0} x0 x4 x30))) (x18 (@prod_fst.{u0, u0} x0 x4 x30) (@and_left (x17 (@prod_fst.{u0, u0} x0 x4 x30)) (x27 (@prod_snd.{u0, u0} x0 x4 x30)) x31)) (x28 (@prod_snd.{u0, u0} x0 x4 x30) (@and_right (x17 (@prod_fst.{u0, u0} x0 x4 x30)) (x27 (@prod_snd.{u0, u0} x0 x4 x30)) x31))))) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (fun (x31 : (@Prod.{u0, u0} x2 x6)) => (fun (x32 : (@Prod.{u0, u0} x0 x4)) => (fun (x33 : (@And (x11 (@prod_fst.{u0, u0} x0 x4 x30) (@prod_fst.{u0, u0} x2 x6 x31) (@prod_fst.{u0, u0} x0 x4 x32)) (x21 (@prod_snd.{u0, u0} x0 x4 x30) (@prod_snd.{u0, u0} x2 x6 x31) (@prod_snd.{u0, u0} x0 x4 x32)))) => (@And.intro (@scale_le.{u0} x3 x12 (@scale_add.{u0} x3 x12 (x13 (@prod_fst.{u0, u0} x0 x4 x32)) (x15 (@prod_fst.{u0, u0} x0 x4 x30) (@prod_fst.{u0, u0} x2 x6 x31))) (@scale_add.{u0} x3 x12 (x13 (@prod_fst.{u0, u0} x0 x4 x30)) (x14 (@prod_fst.{u0, u0} x0 x4 x30) (@prod_fst.{u0, u0} x2 x6 x31)))) (@scale_le.{u0} x7 x22 (@scale_add.{u0} x7 x22 (x23 (@prod_snd.{u0, u0} x0 x4 x32)) (x25 (@prod_snd.{u0, u0} x0 x4 x30) (@prod_snd.{u0, u0} x2 x6 x31))) (@scale_add.{u0} x7 x22 (x23 (@prod_snd.{u0, u0} x0 x4 x30)) (x24 (@prod_snd.{u0, u0} x0 x4 x30) (@prod_snd.{u0, u0} x2 x6 x31)))) (x19 (@prod_fst.{u0, u0} x0 x4 x30) (@prod_fst.{u0, u0} x2 x6 x31) (@prod_fst.{u0, u0} x0 x4 x32) (@and_left (x11 (@prod_fst.{u0, u0} x0 x4 x30) (@prod_fst.{u0, u0} x2 x6 x31) (@prod_fst.{u0, u0} x0 x4 x32)) (x21 (@prod_snd.{u0, u0} x0 x4 x30) (@prod_snd.{u0, u0} x2 x6 x31) (@prod_snd.{u0, u0} x0 x4 x32)) x33)) (x29 (@prod_snd.{u0, u0} x0 x4 x30) (@prod_snd.{u0, u0} x2 x6 x31) (@prod_snd.{u0, u0} x0 x4 x32) (@and_right (x11 (@prod_fst.{u0, u0} x0 x4 x30) (@prod_fst.{u0, u0} x2 x6 x31) (@prod_fst.{u0, u0} x0 x4 x32)) (x21 (@prod_snd.{u0, u0} x0 x4 x30) (@prod_snd.{u0, u0} x2 x6 x31) (@prod_snd.{u0, u0} x0 x4 x32)) x33)))))))) (@And.intro (@Eq.{(((max u0 u0)) + 1)} (∀ (x30 : (@Prod.{u0, u0} x0 x4)), (@Prod.{u0, u0} x1 x5)) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (@Prod.mk.{u0, u0} x1 x5 (x10 (@prod_fst.{u0, u0} x0 x4 x30)) (x20 (@prod_snd.{u0, u0} x0 x4 x30)))) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (@Prod.mk.{u0, u0} x1 x5 (x10 (@prod_fst.{u0, u0} x0 x4 x30)) (x20 (@prod_snd.{u0, u0} x0 x4 x30))))) (@And (@Eq.{(((max u0 u0)) + 1)} (∀ (x30 : (@Prod.{u0, u0} x0 x4)), (@Prod.{u0, u0} x3 x7)) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (@Prod.mk.{u0, u0} x3 x7 (x13 (@prod_fst.{u0, u0} x0 x4 x30)) (x23 (@prod_snd.{u0, u0} x0 x4 x30)))) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (@Prod.mk.{u0, u0} x3 x7 (x13 (@prod_fst.{u0, u0} x0 x4 x30)) (x23 (@prod_snd.{u0, u0} x0 x4 x30))))) (@Eq.{(((max u0 u0)) + 1)} (∀ (x30 : (@Prod.{u0, u0} x0 x4)), (Sort 0)) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (@And (x17 (@prod_fst.{u0, u0} x0 x4 x30)) (x27 (@prod_snd.{u0, u0} x0 x4 x30)))) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (@And (x17 (@prod_fst.{u0, u0} x0 x4 x30)) (x27 (@prod_snd.{u0, u0} x0 x4 x30)))))) (@Eq.refl.{(((max u0 u0)) + 1)} (∀ (x30 : (@Prod.{u0, u0} x0 x4)), (@Prod.{u0, u0} x1 x5)) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (@Prod.mk.{u0, u0} x1 x5 (x10 (@prod_fst.{u0, u0} x0 x4 x30)) (x20 (@prod_snd.{u0, u0} x0 x4 x30))))) (@And.intro (@Eq.{(((max u0 u0)) + 1)} (∀ (x30 : (@Prod.{u0, u0} x0 x4)), (@Prod.{u0, u0} x3 x7)) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (@Prod.mk.{u0, u0} x3 x7 (x13 (@prod_fst.{u0, u0} x0 x4 x30)) (x23 (@prod_snd.{u0, u0} x0 x4 x30)))) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (@Prod.mk.{u0, u0} x3 x7 (x13 (@prod_fst.{u0, u0} x0 x4 x30)) (x23 (@prod_snd.{u0, u0} x0 x4 x30))))) (@Eq.{(((max u0 u0)) + 1)} (∀ (x30 : (@Prod.{u0, u0} x0 x4)), (Sort 0)) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (@And (x17 (@prod_fst.{u0, u0} x0 x4 x30)) (x27 (@prod_snd.{u0, u0} x0 x4 x30)))) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (@And (x17 (@prod_fst.{u0, u0} x0 x4 x30)) (x27 (@prod_snd.{u0, u0} x0 x4 x30))))) (@Eq.refl.{(((max u0 u0)) + 1)} (∀ (x30 : (@Prod.{u0, u0} x0 x4)), (@Prod.{u0, u0} x3 x7)) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (@Prod.mk.{u0, u0} x3 x7 (x13 (@prod_fst.{u0, u0} x0 x4 x30)) (x23 (@prod_snd.{u0, u0} x0 x4 x30))))) (@Eq.refl.{(((max u0 u0)) + 1)} (∀ (x30 : (@Prod.{u0, u0} x0 x4)), (Sort 0)) (fun (x30 : (@Prod.{u0, u0} x0 x4)) => (@And (x17 (@prod_fst.{u0, u0} x0 x4 x30)) (x27 (@prod_snd.{u0, u0} x0 x4 x30)))))))))))))))))) x9))))))))))) x8)))))))))))

end
end DaoliKernelV2Export

end WenCone.micro_zi_composes_to_macro_zi

namespace WenCone.focus_fiber_refl
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

inductive Or : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | inl : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (@Or x0 x1))))
  | inr : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x1), (@Or x0 x1))))

inductive List.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (Sort ((u0) + 1))) where
  | nil : (∀ (x0 : (Sort ((u0) + 1))), (@List x0))
  | cons : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (@List x0)), (@List x0))))

def list_mem.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (@List.{u0} x0)), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : x0) => (fun (x2 : (@List.{u0} x0)) => (@List.rec.{((0) + 1), u0} x0 (fun (x3 : (@List.{u0} x0)) => (Sort 0)) @False (fun (x3 : x0) => (fun (x4 : (@List.{u0} x0)) => (fun (x5 : (Sort 0)) => (@Or (@Eq.{((u0) + 1)} x0 x1 x3) x5)))) x2))))

def SliceFamily.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (Sort (((max u1 (max u0 u2))) + 1))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (∀ (x3 : x1), (∀ (x4 : x0), x2)))))

def focus_fiber.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : (@List.{u1} x1)), (∀ (x5 : x0), (∀ (x6 : x0), (Sort 0)))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)) => (fun (x4 : (@List.{u1} x1)) => (fun (x5 : x0) => (fun (x6 : x0) => (∀ (x7 : x1), (∀ (x8 : (@list_mem.{u1} x1 x7 x4)), (@Eq.{((u2) + 1)} x2 (x3 x7 x6) (x3 x7 x5)))))))))))

theorem focus_fiber_refl.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : (@List.{u1} x1)), (∀ (x5 : x0), (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x5 x5))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)) => (fun (x4 : (@List.{u1} x1)) => (fun (x5 : x0) => (fun (x6 : x1) => (fun (x7 : (@list_mem.{u1} x1 x6 x4)) => (@Eq.refl.{((u2) + 1)} x2 (x3 x6 x5))))))))))

end
end DaoliKernelV2Export

end WenCone.focus_fiber_refl

namespace WenCone.focus_fiber_symm
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

theorem eq_subst.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x2 x3)), (∀ (x5 : (x1 x2)), (x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (∀ (x1 : x0), (Sort 0))) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x2 x3)) => (fun (x5 : (x1 x2)) => (@Eq.rec.{0, u0} x0 x2 (fun (x6 : x0) => (fun (x7 : (@Eq.{u0} x0 x2 x6)) => (x1 x6))) x5 x3 x4)))))))

theorem eq_symm.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : (@Eq.{u0} x0 x1 x2)), (@Eq.{u0} x0 x2 x1))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : (@Eq.{u0} x0 x1 x2)) => (@eq_subst.{u0} x0 (fun (x4 : x0) => (@Eq.{u0} x0 x4 x1)) x1 x2 x3 (@Eq.refl.{u0} x0 x1))))))

inductive Or : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | inl : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (@Or x0 x1))))
  | inr : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x1), (@Or x0 x1))))

inductive List.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (Sort ((u0) + 1))) where
  | nil : (∀ (x0 : (Sort ((u0) + 1))), (@List x0))
  | cons : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (@List x0)), (@List x0))))

def list_mem.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (@List.{u0} x0)), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : x0) => (fun (x2 : (@List.{u0} x0)) => (@List.rec.{((0) + 1), u0} x0 (fun (x3 : (@List.{u0} x0)) => (Sort 0)) @False (fun (x3 : x0) => (fun (x4 : (@List.{u0} x0)) => (fun (x5 : (Sort 0)) => (@Or (@Eq.{((u0) + 1)} x0 x1 x3) x5)))) x2))))

def SliceFamily.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (Sort (((max u1 (max u0 u2))) + 1))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (∀ (x3 : x1), (∀ (x4 : x0), x2)))))

def focus_fiber.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : (@List.{u1} x1)), (∀ (x5 : x0), (∀ (x6 : x0), (Sort 0)))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)) => (fun (x4 : (@List.{u1} x1)) => (fun (x5 : x0) => (fun (x6 : x0) => (∀ (x7 : x1), (∀ (x8 : (@list_mem.{u1} x1 x7 x4)), (@Eq.{((u2) + 1)} x2 (x3 x7 x6) (x3 x7 x5)))))))))))

theorem focus_fiber_symm.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : (@List.{u1} x1)), (∀ (x5 : x0), (∀ (x6 : x0), (∀ (x7 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x5 x6)), (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x6 x5))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)) => (fun (x4 : (@List.{u1} x1)) => (fun (x5 : x0) => (fun (x6 : x0) => (fun (x7 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x5 x6)) => (fun (x8 : x1) => (fun (x9 : (@list_mem.{u1} x1 x8 x4)) => (@eq_symm.{((u2) + 1)} x2 (x3 x8 x6) (x3 x8 x5) (x7 x8 x9))))))))))))

end
end DaoliKernelV2Export

end WenCone.focus_fiber_symm

namespace WenCone.slice_intersection_monotone
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

inductive Or : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | inl : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (@Or x0 x1))))
  | inr : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x1), (@Or x0 x1))))

inductive List.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (Sort ((u0) + 1))) where
  | nil : (∀ (x0 : (Sort ((u0) + 1))), (@List x0))
  | cons : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (@List x0)), (@List x0))))

def list_mem.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (@List.{u0} x0)), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : x0) => (fun (x2 : (@List.{u0} x0)) => (@List.rec.{((0) + 1), u0} x0 (fun (x3 : (@List.{u0} x0)) => (Sort 0)) @False (fun (x3 : x0) => (fun (x4 : (@List.{u0} x0)) => (fun (x5 : (Sort 0)) => (@Or (@Eq.{((u0) + 1)} x0 x1 x3) x5)))) x2))))

def SliceFamily.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (Sort (((max u1 (max u0 u2))) + 1))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (∀ (x3 : x1), (∀ (x4 : x0), x2)))))

def focus_fiber.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : (@List.{u1} x1)), (∀ (x5 : x0), (∀ (x6 : x0), (Sort 0)))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)) => (fun (x4 : (@List.{u1} x1)) => (fun (x5 : x0) => (fun (x6 : x0) => (∀ (x7 : x1), (∀ (x8 : (@list_mem.{u1} x1 x7 x4)), (@Eq.{((u2) + 1)} x2 (x3 x7 x6) (x3 x7 x5)))))))))))

theorem slice_intersection_monotone.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : x1), (∀ (x5 : (@List.{u1} x1)), (∀ (x6 : x0), (∀ (x7 : x0), (∀ (x8 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 (@List.cons.{u1} x1 x4 x5) x6 x7)), (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x5 x6 x7)))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)) => (fun (x4 : x1) => (fun (x5 : (@List.{u1} x1)) => (fun (x6 : x0) => (fun (x7 : x0) => (fun (x8 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 (@List.cons.{u1} x1 x4 x5) x6 x7)) => (fun (x9 : x1) => (fun (x10 : (@list_mem.{u1} x1 x9 x5)) => (x8 x9 (@Or.inr (@Eq.{((u1) + 1)} x1 x9 x4) (@list_mem.{u1} x1 x9 x5) x10)))))))))))))

end
end DaoliKernelV2Export

end WenCone.slice_intersection_monotone

namespace WenCone.coercive_uniformity_blinds
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def Not : (∀ (x0 : (Sort 0)), (Sort 0)) :=
  (fun (x0 : (Sort 0)) => (∀ (x1 : x0), @False))

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

inductive And : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | intro : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (∀ (x3 : x1), (@And x0 x1)))))

theorem and_left : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x0))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x0) (fun (x3 : x0) => (fun (x4 : x1) => x3)) x2))))

theorem and_right : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x1))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x1) (fun (x3 : x0) => (fun (x4 : x1) => x4)) x2))))

inductive Or : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | inl : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (@Or x0 x1))))
  | inr : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x1), (@Or x0 x1))))

inductive List.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (Sort ((u0) + 1))) where
  | nil : (∀ (x0 : (Sort ((u0) + 1))), (@List x0))
  | cons : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (@List x0)), (@List x0))))

def list_mem.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (@List.{u0} x0)), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : x0) => (fun (x2 : (@List.{u0} x0)) => (@List.rec.{((0) + 1), u0} x0 (fun (x3 : (@List.{u0} x0)) => (Sort 0)) @False (fun (x3 : x0) => (fun (x4 : (@List.{u0} x0)) => (fun (x5 : (Sort 0)) => (@Or (@Eq.{((u0) + 1)} x0 x1 x3) x5)))) x2))))

def Box.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : x0), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : x0) => (∀ (x4 : x0), (∀ (x5 : (x1 x3 x4)), (x2 x4)))))))

def Closed.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (∀ (x3 : x0), (∀ (x4 : (x2 x3)), (@Box.{u0} x0 x1 x2 x3))))))

theorem agree_refutes_closed_cert.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : (x1 x3 x4)), (∀ (x6 : (x2 x3)), (∀ (x7 : (@Not (x2 x4))), (∀ (x8 : (∀ (x8 : x0), (Sort 0))), (∀ (x9 : (@Closed.{u0} x0 x1 x8)), (@And (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10)))), (@Not (x8 x3))) (@And (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10)))), (x8 x4)) (@Not (@And (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10))) (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10))))))))))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : (x1 x3 x4)) => (fun (x6 : (x2 x3)) => (fun (x7 : (@Not (x2 x4))) => (fun (x8 : (∀ (x8 : x0), (Sort 0))) => (fun (x9 : (@Closed.{u0} x0 x1 x8)) => (@And.intro (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10)))), (@Not (x8 x3))) (@And (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10)))), (x8 x4)) (@Not (@And (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10))) (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10)))))) (fun (x10 : (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10)))) => (fun (x11 : (x8 x3)) => (x7 (x10 x4 (x9 x3 x11 x4 x5))))) (@And.intro (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10)))), (x8 x4)) (@Not (@And (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10))) (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10))))) (fun (x10 : (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10)))) => (x9 x3 (x10 x3 x6) x4 x5)) (fun (x10 : (@And (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10))) (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10))))) => (x7 (@and_right (∀ (x11 : x0), (∀ (x12 : (x2 x11)), (x8 x11))) (∀ (x11 : x0), (∀ (x12 : (x8 x11)), (x2 x11))) x10 x4 (x9 x3 (@and_left (∀ (x11 : x0), (∀ (x12 : (x2 x11)), (x8 x11))) (∀ (x11 : x0), (∀ (x12 : (x8 x11)), (x2 x11))) x10 x3 x6) x4 x5))))))))))))))))

def SliceFamily.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (Sort (((max u1 (max u0 u2))) + 1))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (∀ (x3 : x1), (∀ (x4 : x0), x2)))))

def focus_fiber.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : (@List.{u1} x1)), (∀ (x5 : x0), (∀ (x6 : x0), (Sort 0)))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)) => (fun (x4 : (@List.{u1} x1)) => (fun (x5 : x0) => (fun (x6 : x0) => (∀ (x7 : x1), (∀ (x8 : (@list_mem.{u1} x1 x7 x4)), (@Eq.{((u2) + 1)} x2 (x3 x7 x6) (x3 x7 x5)))))))))))

theorem slice_intersection_monotone.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : x1), (∀ (x5 : (@List.{u1} x1)), (∀ (x6 : x0), (∀ (x7 : x0), (∀ (x8 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 (@List.cons.{u1} x1 x4 x5) x6 x7)), (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x5 x6 x7)))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)) => (fun (x4 : x1) => (fun (x5 : (@List.{u1} x1)) => (fun (x6 : x0) => (fun (x7 : x0) => (fun (x8 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 (@List.cons.{u1} x1 x4 x5) x6 x7)) => (fun (x9 : x1) => (fun (x10 : (@list_mem.{u1} x1 x9 x5)) => (x8 x9 (@Or.inr (@Eq.{((u1) + 1)} x1 x9 x4) (@list_mem.{u1} x1 x9 x5) x10)))))))))))))

theorem coercive_uniformity_blinds.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : (@List.{u1} x1)), (∀ (x5 : x1), (∀ (x6 : (∀ (x6 : x0), (Sort 0))), (∀ (x7 : x0), (∀ (x8 : x0), (∀ (x9 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x7 x8)), (∀ (x10 : (@Not (@Eq.{((u2) + 1)} x2 (x3 x5 x8) (x3 x5 x7)))), (∀ (x11 : (x6 x7)), (∀ (x12 : (@Not (x6 x8))), (@And (∀ (x13 : (∀ (x13 : x0), (Sort 0))), (∀ (x14 : (@Closed.{u0} x0 (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4) x13)), (@Not (@And (∀ (x15 : x0), (∀ (x16 : (x6 x15)), (x13 x15))) (∀ (x15 : x0), (∀ (x16 : (x13 x15)), (x6 x15))))))) (@And (∀ (x13 : x0), (∀ (x14 : x0), (∀ (x15 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 (@List.cons.{u1} x1 x5 x4) x13 x14)), (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x13 x14)))) (@Not (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 (@List.cons.{u1} x1 x5 x4) x7 x8))))))))))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)) => (fun (x4 : (@List.{u1} x1)) => (fun (x5 : x1) => (fun (x6 : (∀ (x6 : x0), (Sort 0))) => (fun (x7 : x0) => (fun (x8 : x0) => (fun (x9 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x7 x8)) => (fun (x10 : (@Not (@Eq.{((u2) + 1)} x2 (x3 x5 x8) (x3 x5 x7)))) => (fun (x11 : (x6 x7)) => (fun (x12 : (@Not (x6 x8))) => (@And.intro (∀ (x13 : (∀ (x13 : x0), (Sort 0))), (∀ (x14 : (@Closed.{u0} x0 (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4) x13)), (@Not (@And (∀ (x15 : x0), (∀ (x16 : (x6 x15)), (x13 x15))) (∀ (x15 : x0), (∀ (x16 : (x13 x15)), (x6 x15))))))) (@And (∀ (x13 : x0), (∀ (x14 : x0), (∀ (x15 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 (@List.cons.{u1} x1 x5 x4) x13 x14)), (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x13 x14)))) (@Not (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 (@List.cons.{u1} x1 x5 x4) x7 x8))) (fun (x13 : (∀ (x13 : x0), (Sort 0))) => (fun (x14 : (@Closed.{u0} x0 (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4) x13)) => (@and_right (∀ (x15 : (∀ (x15 : x0), (∀ (x16 : (x6 x15)), (x13 x15)))), (x13 x8)) (@Not (@And (∀ (x15 : x0), (∀ (x16 : (x6 x15)), (x13 x15))) (∀ (x15 : x0), (∀ (x16 : (x13 x15)), (x6 x15))))) (@and_right (∀ (x15 : (∀ (x15 : x0), (∀ (x16 : (x13 x15)), (x6 x15)))), (@Not (x13 x7))) (@And (∀ (x15 : (∀ (x15 : x0), (∀ (x16 : (x6 x15)), (x13 x15)))), (x13 x8)) (@Not (@And (∀ (x15 : x0), (∀ (x16 : (x6 x15)), (x13 x15))) (∀ (x15 : x0), (∀ (x16 : (x13 x15)), (x6 x15)))))) (@agree_refutes_closed_cert.{u0} x0 (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4) x6 x7 x8 x9 x11 x12 x13 x14))))) (@And.intro (∀ (x13 : x0), (∀ (x14 : x0), (∀ (x15 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 (@List.cons.{u1} x1 x5 x4) x13 x14)), (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x13 x14)))) (@Not (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 (@List.cons.{u1} x1 x5 x4) x7 x8)) (fun (x13 : x0) => (fun (x14 : x0) => (fun (x15 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 (@List.cons.{u1} x1 x5 x4) x13 x14)) => (@slice_intersection_monotone.{u0, u1, u2} x0 x1 x2 x3 x5 x4 x13 x14 x15)))) (fun (x13 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 (@List.cons.{u1} x1 x5 x4) x7 x8)) => (x10 (x13 x5 (@Or.inl (@Eq.{((u1) + 1)} x1 x5 x5) (@list_mem.{u1} x1 x5 x4) (@Eq.refl.{((u1) + 1)} x1 x5))))))))))))))))))))

end
end DaoliKernelV2Export

end WenCone.coercive_uniformity_blinds

namespace WenCone.focus_emerges_at_intersection
set_option autoImplicit false
set_option genInjectivity false
set_option linter.unusedVariables false

namespace DaoliKernelV2Export
noncomputable section

inductive False : (Sort 0) where

def Not : (∀ (x0 : (Sort 0)), (Sort 0)) :=
  (fun (x0 : (Sort 0)) => (∀ (x1 : x0), @False))

inductive Eq.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) where
  | refl : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (@Eq x0 x1 x1)))

theorem eq_subst.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : x0), (∀ (x4 : (@Eq.{u0} x0 x2 x3)), (∀ (x5 : (x1 x2)), (x1 x3))))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : (∀ (x1 : x0), (Sort 0))) => (fun (x2 : x0) => (fun (x3 : x0) => (fun (x4 : (@Eq.{u0} x0 x2 x3)) => (fun (x5 : (x1 x2)) => (@Eq.rec.{0, u0} x0 x2 (fun (x6 : x0) => (fun (x7 : (@Eq.{u0} x0 x2 x6)) => (x1 x6))) x5 x3 x4)))))))

theorem eq_symm.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : x0), (∀ (x2 : x0), (∀ (x3 : (@Eq.{u0} x0 x1 x2)), (@Eq.{u0} x0 x2 x1))))) :=
  (fun (x0 : (Sort u0)) => (fun (x1 : x0) => (fun (x2 : x0) => (fun (x3 : (@Eq.{u0} x0 x1 x2)) => (@eq_subst.{u0} x0 (fun (x4 : x0) => (@Eq.{u0} x0 x4 x1)) x1 x2 x3 (@Eq.refl.{u0} x0 x1))))))

inductive And : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | intro : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (∀ (x3 : x1), (@And x0 x1)))))

theorem and_left : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x0))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x0) (fun (x3 : x0) => (fun (x4 : x1) => x3)) x2))))

theorem and_right : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : (@And x0 x1)), x1))) :=
  (fun (x0 : (Sort 0)) => (fun (x1 : (Sort 0)) => (fun (x2 : (@And x0 x1)) => (@And.rec.{0} x0 x1 (fun (x3 : (@And x0 x1)) => x1) (fun (x3 : x0) => (fun (x4 : x1) => x4)) x2))))

inductive Or : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (Sort 0))) where
  | inl : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x0), (@Or x0 x1))))
  | inr : (∀ (x0 : (Sort 0)), (∀ (x1 : (Sort 0)), (∀ (x2 : x1), (@Or x0 x1))))

inductive Exists.{u0} : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (Sort 0))) where
  | intro : (∀ (x0 : (Sort u0)), (∀ (x1 : (∀ (x1 : x0), (Sort 0))), (∀ (x2 : x0), (∀ (x3 : (x1 x2)), (@Exists x0 x1)))))

inductive List.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (Sort ((u0) + 1))) where
  | nil : (∀ (x0 : (Sort ((u0) + 1))), (@List x0))
  | cons : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (@List x0)), (@List x0))))

def list_mem.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : x0), (∀ (x2 : (@List.{u0} x0)), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : x0) => (fun (x2 : (@List.{u0} x0)) => (@List.rec.{((0) + 1), u0} x0 (fun (x3 : (@List.{u0} x0)) => (Sort 0)) @False (fun (x3 : x0) => (fun (x4 : (@List.{u0} x0)) => (fun (x5 : (Sort 0)) => (@Or (@Eq.{((u0) + 1)} x0 x1 x3) x5)))) x2))))

def Box.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : x0), (Sort 0))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : x0) => (∀ (x4 : x0), (∀ (x5 : (x1 x3 x4)), (x2 x4)))))))

def Closed.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (Sort 0)))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (∀ (x3 : x0), (∀ (x4 : (x2 x3)), (@Box.{u0} x0 x1 x2 x3))))))

theorem agree_refutes_closed_cert.{u0} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))), (∀ (x2 : (∀ (x2 : x0), (Sort 0))), (∀ (x3 : x0), (∀ (x4 : x0), (∀ (x5 : (x1 x3 x4)), (∀ (x6 : (x2 x3)), (∀ (x7 : (@Not (x2 x4))), (∀ (x8 : (∀ (x8 : x0), (Sort 0))), (∀ (x9 : (@Closed.{u0} x0 x1 x8)), (@And (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10)))), (@Not (x8 x3))) (@And (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10)))), (x8 x4)) (@Not (@And (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10))) (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10))))))))))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (∀ (x1 : x0), (∀ (x2 : x0), (Sort 0)))) => (fun (x2 : (∀ (x2 : x0), (Sort 0))) => (fun (x3 : x0) => (fun (x4 : x0) => (fun (x5 : (x1 x3 x4)) => (fun (x6 : (x2 x3)) => (fun (x7 : (@Not (x2 x4))) => (fun (x8 : (∀ (x8 : x0), (Sort 0))) => (fun (x9 : (@Closed.{u0} x0 x1 x8)) => (@And.intro (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10)))), (@Not (x8 x3))) (@And (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10)))), (x8 x4)) (@Not (@And (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10))) (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10)))))) (fun (x10 : (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10)))) => (fun (x11 : (x8 x3)) => (x7 (x10 x4 (x9 x3 x11 x4 x5))))) (@And.intro (∀ (x10 : (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10)))), (x8 x4)) (@Not (@And (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10))) (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10))))) (fun (x10 : (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10)))) => (x9 x3 (x10 x3 x6) x4 x5)) (fun (x10 : (@And (∀ (x10 : x0), (∀ (x11 : (x2 x10)), (x8 x10))) (∀ (x10 : x0), (∀ (x11 : (x8 x10)), (x2 x10))))) => (x7 (@and_right (∀ (x11 : x0), (∀ (x12 : (x2 x11)), (x8 x11))) (∀ (x11 : x0), (∀ (x12 : (x8 x11)), (x2 x11))) x10 x4 (x9 x3 (@and_left (∀ (x11 : x0), (∀ (x12 : (x2 x11)), (x8 x11))) (∀ (x11 : x0), (∀ (x12 : (x8 x11)), (x2 x11))) x10 x3 x6) x4 x5))))))))))))))))

def SliceFamily.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (Sort (((max u1 (max u0 u2))) + 1))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (∀ (x3 : x1), (∀ (x4 : x0), x2)))))

def focus_fiber.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : (@List.{u1} x1)), (∀ (x5 : x0), (∀ (x6 : x0), (Sort 0)))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)) => (fun (x4 : (@List.{u1} x1)) => (fun (x5 : x0) => (fun (x6 : x0) => (∀ (x7 : x1), (∀ (x8 : (@list_mem.{u1} x1 x7 x4)), (@Eq.{((u2) + 1)} x2 (x3 x7 x6) (x3 x7 x5)))))))))))

theorem focus_fiber_refl.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : (@List.{u1} x1)), (∀ (x5 : x0), (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x5 x5))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)) => (fun (x4 : (@List.{u1} x1)) => (fun (x5 : x0) => (fun (x6 : x1) => (fun (x7 : (@list_mem.{u1} x1 x6 x4)) => (@Eq.refl.{((u2) + 1)} x2 (x3 x6 x5))))))))))

theorem focus_fiber_symm.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : (@List.{u1} x1)), (∀ (x5 : x0), (∀ (x6 : x0), (∀ (x7 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x5 x6)), (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x6 x5))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)) => (fun (x4 : (@List.{u1} x1)) => (fun (x5 : x0) => (fun (x6 : x0) => (fun (x7 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x5 x6)) => (fun (x8 : x1) => (fun (x9 : (@list_mem.{u1} x1 x8 x4)) => (@eq_symm.{((u2) + 1)} x2 (x3 x8 x6) (x3 x8 x5) (x7 x8 x9))))))))))))

theorem focus_emerges_at_intersection.{u0, u1, u2} : (∀ (x0 : (Sort ((u0) + 1))), (∀ (x1 : (Sort ((u1) + 1))), (∀ (x2 : (Sort ((u2) + 1))), (∀ (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)), (∀ (x4 : (@List.{u1} x1)), (∀ (x5 : (∀ (x5 : x0), (∀ (x6 : x0), (∀ (x7 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x5 x6)), (@Eq.{((u0) + 1)} x0 x5 x6))))), (@And (∀ (x6 : x0), (∀ (x7 : x0), (@And (∀ (x8 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x6 x7)), (@Eq.{((u0) + 1)} x0 x7 x6)) (∀ (x8 : (@Eq.{((u0) + 1)} x0 x7 x6)), (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x6 x7))))) (∀ (x6 : x1), (∀ (x7 : (∀ (x7 : x0), (Sort 0))), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (@list_mem.{u1} x1 x6 x4)), (∀ (x11 : (@Eq.{((u2) + 1)} x2 (x3 x6 x9) (x3 x6 x8))), (∀ (x12 : (x7 x8)), (∀ (x13 : (@Not (x7 x9))), (@And (∀ (x14 : (∀ (x14 : x0), (Sort 0))), (∀ (x15 : (@Closed.{u0} x0 (fun (x15 : x0) => (fun (x16 : x0) => (@Eq.{((u2) + 1)} x2 (x3 x6 x16) (x3 x6 x15)))) x14)), (@Not (@And (∀ (x16 : x0), (∀ (x17 : (x7 x16)), (x14 x16))) (∀ (x16 : x0), (∀ (x17 : (x14 x16)), (x7 x16))))))) (@Exists.{((u0) + 1)} (∀ (x14 : x0), (Sort 0)) (fun (x14 : (∀ (x14 : x0), (Sort 0))) => (@And (@Closed.{u0} x0 (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4) x14) (∀ (x15 : x0), (@And (∀ (x16 : (x14 x15)), (x7 x15)) (∀ (x16 : (x7 x15)), (x14 x15))))))))))))))))))))))) :=
  (fun (x0 : (Sort ((u0) + 1))) => (fun (x1 : (Sort ((u1) + 1))) => (fun (x2 : (Sort ((u2) + 1))) => (fun (x3 : (@SliceFamily.{u0, u1, u2} x0 x1 x2)) => (fun (x4 : (@List.{u1} x1)) => (fun (x5 : (∀ (x5 : x0), (∀ (x6 : x0), (∀ (x7 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x5 x6)), (@Eq.{((u0) + 1)} x0 x5 x6))))) => (@And.intro (∀ (x6 : x0), (∀ (x7 : x0), (@And (∀ (x8 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x6 x7)), (@Eq.{((u0) + 1)} x0 x7 x6)) (∀ (x8 : (@Eq.{((u0) + 1)} x0 x7 x6)), (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x6 x7))))) (∀ (x6 : x1), (∀ (x7 : (∀ (x7 : x0), (Sort 0))), (∀ (x8 : x0), (∀ (x9 : x0), (∀ (x10 : (@list_mem.{u1} x1 x6 x4)), (∀ (x11 : (@Eq.{((u2) + 1)} x2 (x3 x6 x9) (x3 x6 x8))), (∀ (x12 : (x7 x8)), (∀ (x13 : (@Not (x7 x9))), (@And (∀ (x14 : (∀ (x14 : x0), (Sort 0))), (∀ (x15 : (@Closed.{u0} x0 (fun (x15 : x0) => (fun (x16 : x0) => (@Eq.{((u2) + 1)} x2 (x3 x6 x16) (x3 x6 x15)))) x14)), (@Not (@And (∀ (x16 : x0), (∀ (x17 : (x7 x16)), (x14 x16))) (∀ (x16 : x0), (∀ (x17 : (x14 x16)), (x7 x16))))))) (@Exists.{((u0) + 1)} (∀ (x14 : x0), (Sort 0)) (fun (x14 : (∀ (x14 : x0), (Sort 0))) => (@And (@Closed.{u0} x0 (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4) x14) (∀ (x15 : x0), (@And (∀ (x16 : (x14 x15)), (x7 x15)) (∀ (x16 : (x7 x15)), (x14 x15)))))))))))))))) (fun (x6 : x0) => (fun (x7 : x0) => (@And.intro (∀ (x8 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x6 x7)), (@Eq.{((u0) + 1)} x0 x7 x6)) (∀ (x8 : (@Eq.{((u0) + 1)} x0 x7 x6)), (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x6 x7)) (fun (x8 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x6 x7)) => (x5 x7 x6 (@focus_fiber_symm.{u0, u1, u2} x0 x1 x2 x3 x4 x6 x7 x8))) (fun (x8 : (@Eq.{((u0) + 1)} x0 x7 x6)) => (@eq_subst.{((u0) + 1)} x0 (fun (x9 : x0) => (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x6 x9)) x6 x7 (@eq_symm.{((u0) + 1)} x0 x7 x6 x8) (@focus_fiber_refl.{u0, u1, u2} x0 x1 x2 x3 x4 x6)))))) (fun (x6 : x1) => (fun (x7 : (∀ (x7 : x0), (Sort 0))) => (fun (x8 : x0) => (fun (x9 : x0) => (fun (x10 : (@list_mem.{u1} x1 x6 x4)) => (fun (x11 : (@Eq.{((u2) + 1)} x2 (x3 x6 x9) (x3 x6 x8))) => (fun (x12 : (x7 x8)) => (fun (x13 : (@Not (x7 x9))) => (@And.intro (∀ (x14 : (∀ (x14 : x0), (Sort 0))), (∀ (x15 : (@Closed.{u0} x0 (fun (x15 : x0) => (fun (x16 : x0) => (@Eq.{((u2) + 1)} x2 (x3 x6 x16) (x3 x6 x15)))) x14)), (@Not (@And (∀ (x16 : x0), (∀ (x17 : (x7 x16)), (x14 x16))) (∀ (x16 : x0), (∀ (x17 : (x14 x16)), (x7 x16))))))) (@Exists.{((u0) + 1)} (∀ (x14 : x0), (Sort 0)) (fun (x14 : (∀ (x14 : x0), (Sort 0))) => (@And (@Closed.{u0} x0 (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4) x14) (∀ (x15 : x0), (@And (∀ (x16 : (x14 x15)), (x7 x15)) (∀ (x16 : (x7 x15)), (x14 x15))))))) (fun (x14 : (∀ (x14 : x0), (Sort 0))) => (fun (x15 : (@Closed.{u0} x0 (fun (x15 : x0) => (fun (x16 : x0) => (@Eq.{((u2) + 1)} x2 (x3 x6 x16) (x3 x6 x15)))) x14)) => (@and_right (∀ (x16 : (∀ (x16 : x0), (∀ (x17 : (x7 x16)), (x14 x16)))), (x14 x9)) (@Not (@And (∀ (x16 : x0), (∀ (x17 : (x7 x16)), (x14 x16))) (∀ (x16 : x0), (∀ (x17 : (x14 x16)), (x7 x16))))) (@and_right (∀ (x16 : (∀ (x16 : x0), (∀ (x17 : (x14 x16)), (x7 x16)))), (@Not (x14 x8))) (@And (∀ (x16 : (∀ (x16 : x0), (∀ (x17 : (x7 x16)), (x14 x16)))), (x14 x9)) (@Not (@And (∀ (x16 : x0), (∀ (x17 : (x7 x16)), (x14 x16))) (∀ (x16 : x0), (∀ (x17 : (x14 x16)), (x7 x16)))))) (@agree_refutes_closed_cert.{u0} x0 (fun (x16 : x0) => (fun (x17 : x0) => (@Eq.{((u2) + 1)} x2 (x3 x6 x17) (x3 x6 x16)))) x7 x8 x9 x11 x12 x13 x14 x15))))) (@Exists.intro.{((u0) + 1)} (∀ (x14 : x0), (Sort 0)) (fun (x14 : (∀ (x14 : x0), (Sort 0))) => (@And (@Closed.{u0} x0 (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4) x14) (∀ (x15 : x0), (@And (∀ (x16 : (x14 x15)), (x7 x15)) (∀ (x16 : (x7 x15)), (x14 x15)))))) x7 (@And.intro (@Closed.{u0} x0 (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4) x7) (∀ (x14 : x0), (@And (∀ (x15 : (x7 x14)), (x7 x14)) (∀ (x15 : (x7 x14)), (x7 x14)))) (fun (x14 : x0) => (fun (x15 : (x7 x14)) => (fun (x16 : x0) => (fun (x17 : (@focus_fiber.{u0, u1, u2} x0 x1 x2 x3 x4 x14 x16)) => (@eq_subst.{((u0) + 1)} x0 x7 x14 x16 (@eq_symm.{((u0) + 1)} x0 x16 x14 (x5 x16 x14 (@focus_fiber_symm.{u0, u1, u2} x0 x1 x2 x3 x4 x14 x16 x17))) x15))))) (fun (x14 : x0) => (@And.intro (∀ (x15 : (x7 x14)), (x7 x14)) (∀ (x15 : (x7 x14)), (x7 x14)) (fun (x15 : (x7 x14)) => x15) (fun (x15 : (x7 x14)) => x15)))))))))))))))))))))

end
end DaoliKernelV2Export

end WenCone.focus_emerges_at_intersection
