namespace DaoliKernelExport
open SurfaceMachine
example : ∀ (s : Surface) (g : Scope) (m : EntryMode) (ty : Option Ty) (e : Expr),
    CanonicalRepresentable g m ty e →
    Exists Bits (fun t => And
      (Eq (Result Bits) (print_S s g m e) (@Result.ok Bits t))
      (Eq (Result Expr) (parse_S s g m ty (fuel_bound t) t) (@Result.ok Expr e))) :=
  @SurfaceMachine.tri_surface_roundtrip_total
end DaoliKernelExport
#print axioms DaoliKernelExport.SurfaceMachine.tri_surface_roundtrip_total
