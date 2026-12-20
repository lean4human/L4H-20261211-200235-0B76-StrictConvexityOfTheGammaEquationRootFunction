import Target
import GammaRoot

theorem wishpool_solution : wishpool_target_prop := by
  exact ⟨GammaRoot.h, fun _ hx _ => GammaRoot.h_root hx, GammaRoot.h_strict_convex⟩
