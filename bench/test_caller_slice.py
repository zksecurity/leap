"""python3 -m unittest test_caller_slice, in bench/."""
import unittest

from caller_slice import caller_slice

MANAGER = '0::/user.slice/user-1000.slice/user@1000.service'


class CallerSliceTest(unittest.TestCase):
    def test_a_scope_joins_the_innermost_slice(self):
        self.assertEqual(caller_slice(f'{MANAGER}/leap.slice/leap-build.slice/leap-build-1a.slice/leap-build-1a.scope\n'),
                         'leap-build-1a.slice')
        self.assertEqual(caller_slice(f'{MANAGER}/app.slice/some.service\n'), 'app.slice')

    def test_a_caller_outside_the_user_manager_gets_the_default(self):
        self.assertEqual(caller_slice('0::/user.slice/user-1000.slice/session-7.scope\n'), 'app.slice')
        self.assertEqual(caller_slice('0::/user.slice/user-1000.slice/user-1000-jobs.slice/remote-job-1.scope\n'), 'app.slice')
        self.assertEqual(caller_slice('0::/system.slice/ssh.service\n'), 'app.slice')

    def test_a_unit_beside_the_slices_gets_the_default(self):
        self.assertEqual(caller_slice(f'{MANAGER}/init.scope\n'), 'app.slice')


if __name__ == '__main__':
    unittest.main()
