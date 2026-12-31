module

public import LeapRefinement.Transfer.Twin.ProjectionReplay
import LeapRefinement.Transfer.Twin.ArtifactEncode
import LeapRefinement.Transfer.Twin.ReplayType
meta import LeapRefinement.Transfer.Derive

/-! Source replay for the two reserved vlean signatures, including mapped names and terms. -/

public section

derive_transfer_source Leap.Host.Transfer.vlean.cert.is_bvar_src
  from Leap.Host.Twin.Body.Kernel.vlean.cert.is_bvar
  with "0.0.0.0" "0.0.1.0"

derive_transfer_source Leap.Host.Transfer.vlean.cert.is_const_no_levels_src
  from Leap.Host.Twin.Body.Kernel.vlean.cert.is_const_no_levels
  with "0.0.0.0" "0.0.1.0"

derive_transfer_source Leap.Host.Transfer.vlean.cert.is_level_zero_src
  from Leap.Host.Twin.Body.Kernel.vlean.cert.is_level_zero
  with "0.1.0.0"

derive_transfer_source Leap.Host.Transfer.vlean.cert.is_sort_zero_src
  from Leap.Host.Twin.Body.Kernel.vlean.cert.is_sort_zero
  with "0.0.0.0" "0.0.1.0" "0.1.0.0"

derive_transfer_source Leap.Host.Transfer.vlean.cert.is_vlean_accepted_type_src
  from Leap.Host.Twin.Body.Kernel.vlean.cert.is_vlean_accepted_type
  with "0.0.0.0" "0.0.1.0" "0.1.0.0"

derive_transfer_source Leap.Host.Transfer.vlean.cert.is_vlean_accepted_body_src
  from Leap.Host.Twin.Body.Kernel.vlean.cert.is_vlean_accepted_body
  with "0.0.0.0" "0.0.1.0" "0.1.0.0"

derive_transfer_source Leap.Host.Transfer.vlean.cert.is_canonical_two_part_src
  from Leap.Host.Twin.Body.Kernel.vlean.cert.is_canonical_two_part
  with "0.3.0"

derive_transfer_source Leap.Host.Transfer.vlean.cert.is_canonical_vlean_accepted_src
  from Leap.Host.Twin.Body.Kernel.vlean.cert.is_canonical_vlean_accepted
  with "0.3.0"

derive_transfer_source Leap.Host.Transfer.vlean.cert.is_vlean_sound_type_src
  from Leap.Host.Twin.Body.Kernel.vlean.cert.is_vlean_sound_type
  with "0.0" "0.3.0" "1.0.0.0" "1.0.1.0" "1.1.0.0"
