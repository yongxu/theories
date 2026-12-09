open DaoliKernelExport.FW

example : ∀ (m : FinModel) (cl : ClaimCore), NonDegenerate m cl → IndicesInBounds m →
    DaoliKernelExport.Eq DaoliKernelExport.Bool (b1_replay m cl) DaoliKernelExport.Bool.true →
    DaoliKernelExport.Exists Bytes (fun bytes => DaoliKernelExport.And
      (DaoliKernelExport.Eq (Result Bytes) (emit_dcert_bytes m cl) (@Result.ok Bytes bytes))
      (DaoliKernelExport.Eq (Result Effect) (kernel_check_bytes (budget_for m cl) (negated_closed_goal cl) bytes)
        (@Result.ok Effect Effect.cleanS1))) := @DaoliKernelExport.FW.target_b_replay_and_kernel_soundness

#print axioms DaoliKernelExport.FW.target_b_replay_and_kernel_soundness
