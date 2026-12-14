import Target
import GordonOrder18
import GordonOrder20

theorem wishpool_solution : wishpool_target_prop :=
  ⟨GordonCertificate.order18_classified, GordonCertificate.order20_classified⟩
