import WhenToLook
import OldRepeat

/-! All active words, with observations before every pulse and
after the final one. Work backwards using the very same pulses. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

open OneLook

abbrev walk (h : H) (xs : List Bool) := sendWord h false xs

def front (h : H) : List Bool → Log
  | [] => []
  | b::bs => port h :: front (hit h b) bs

def path (h : H) (xs : List Bool) := front h xs ++ [port (walk h xs)]

theorem walk_cons (h : H) (b : Bool) (xs : List Bool) :
    walk h (b::xs) = walk (hit h b) xs := rfl

theorem walk_append (h : H) (xs ys : List Bool) :
    walk h (xs++ys) = walk (walk h xs) ys := List.foldl_append

theorem front_append (h : H) (xs ys : List Bool) :
    front h (xs++ys) = front h xs ++ front (walk h xs) ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons a xs ih => rw [List.cons_append,front,ih,front,walk_cons,List.cons_append]

theorem path_append (h : H) (xs ys : List Bool) :
    path h (xs++ys) = front h xs ++ path (walk h xs) ys := by
  rw [path,front_append,List.append_assoc,walk_append]; rfl

theorem path_cons (h : H) (b : Bool) (xs : List Bool) :
    path h (b::xs) = port h :: path (hit h b) xs := rfl

theorem eq_walk {h g : H} (eq : outside h = outside g) (xs : List Bool) :
    outside (walk h xs) = outside (walk g xs) := congruent _ _ _ _ eq

theorem eq_path {h g : H} (eq : outside h = outside g) (xs : List Bool) :
    path h xs = path g xs := by
  induction xs generalizing h g with
  | nil => change [port h] = [port g]; rw [read_outside,read_outside,eq]
  | cons a xs ih =>
    rw [path_cons,path_cons,read_outside,read_outside,eq,ih (h:=hit h a) (g:=hit g a) (by rw [hit_outside,hit_outside,eq])]

theorem reverse_walk (h : H) (xs : List Bool) :
    outside (walk (walk h xs) xs.reverse) = outside h := by
  induction xs generalizing h with
  | nil => rfl
  | cons a xs ih =>
    rw [List.reverse_cons,walk_cons,walk_append,walk_cons]
    change outside (hit _ a) = _
    rw [hit_outside,ih,hit_outside]; omega

theorem reverse_path (h g : H) (xs : List Bool) (ends : outside (walk h xs) = outside g) :
    path g xs.reverse = (path h xs).reverse := by
  induction xs generalizing h with
  | nil =>
    change [port g] = [port h]
    rw [read_outside,read_outside,← ends]; rfl
  | cons b xs ih =>
    rw [walk_cons] at ends
    rw [path_cons,List.reverse_cons,List.reverse_cons,path_append,path_cons,← ih (hit h b) ends]
    have near : outside (walk g xs.reverse) = outside (hit h b) :=
      (eq_walk ends.symm xs.reverse).trans (reverse_walk (hit h b) xs)
    have last : port (hit (walk g xs.reverse) b) = port h := by
      rw [read_outside,read_outside,hit_outside,near,hit_outside]; congr 1; omega
    change front g xs.reverse ++ (_ :: [port (hit (walk g xs.reverse) b)]) =
      (front g xs.reverse ++ [port (walk g xs.reverse)]) ++ [port h]
    rw [last,List.append_assoc]; rfl

/-- Cut at any position. Both ends run towards the middle. -/
theorem halves (h g : H) (us vs : List Bool)
    (ends : outside (walk h (us++vs)) = outside g) :
    path h (us++vs) =
      (front h us ++ [port (walk g vs.reverse)]) ++ (front g vs.reverse).reverse := by
  rw [path_append,← List.reverse_reverse (path (walk h us) vs),
    ← reverse_path (walk h us) g vs (by rwa [walk_append] at ends),
    path,List.reverse_append,List.append_assoc]
  rfl

theorem return_middle (h g : H) (us vs : List Bool)
    (ends : outside (walk h (us++vs)) = outside g) :
    outside (walk g vs.reverse) = outside (walk h us) := by
  rw [walk_append] at ends
  exact (eq_walk ends.symm vs.reverse).trans (reverse_walk _ _)

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
