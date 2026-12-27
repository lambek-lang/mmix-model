import MMIXDemo.Proofs.ArchCorrect
import MMIXDemo.Image
import MMIXWare.Proofs.LoadStart
import MMIXWare.Proofs.Refine

namespace MMIXDemo
open MMIX Logic MMIXWare

theorem compile_correct (p : Program) (args : LaunchArgs)
    (hArgs : LaunchArgsWF args) (hStack : ProgramFitsStack p)
    {ω : Type} (W : World ω) (env : ω)
    (hWorld : AdmitsStdout W env (expectedStdout p)) :
    ∃ w, loadBytes (emit (compileImage p)) args = .ok w ∧
      Total wareStep W (Result p) w env [] 0 := by
  obtain ⟨a,w,load,ref,start⟩ := loadStart (compileImage_wf p) hArgs
  refine ⟨w,load,total_refines ref ?_⟩
  exact demo_arch_total p hStack W env hWorld a (image_code p start.static)
    start.pc start.ord start.stack (by rw [start.locals]; rfl)

def Verified (p : Program) : Prop :=
  ∀ (args : LaunchArgs), LaunchArgsWF args → ∀ {ω : Type} (W : World ω) (env : ω),
    AdmitsStdout W env (expectedStdout p) →
    ∃ w, loadBytes (emit (compileImage p)) args = .ok w ∧
      Total wareStep W (Result p) w env [] 0

theorem demoDeepRec_correct : Verified demoDeepRec :=
  fun args h => compile_correct demoDeepRec args h (by change 1+3*120+32 ≤ stackCapOctas; decide)

theorem demoTailLoop_correct : Verified demoTailLoop :=
  fun args h => compile_correct demoTailLoop args h (by change 100 < 2^64; decide)

theorem demoExpr_correct : Verified demoExpr :=
  fun args h => compile_correct demoExpr args h True.intro

end MMIXDemo
