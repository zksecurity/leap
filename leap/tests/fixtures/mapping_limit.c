// Loaded only by a disposable fixture build: a process maps no more of files once it has MAPPINGS mappings, as under a
// vm.max_map_count of that number. The system tells the number in the file TOLD_MAPPINGS, or as it is without it.
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>

static int open_told(const char *path, int flags, int mode) {
    const char *told = getenv("TOLD_MAPPINGS");
    if (told && !strcmp(path, "/proc/sys/vm/max_map_count")) path = told;
    return syscall(SYS_openat, AT_FDCWD, path, flags, mode);
}

int open(const char *path, int flags, ...) {
    va_list args;
    va_start(args, flags);
    int mode = va_arg(args, int);
    va_end(args);
    return open_told(path, flags, mode);
}

int open64(const char *path, int flags, ...) {
    va_list args;
    va_start(args, flags);
    int mode = va_arg(args, int);
    va_end(args);
    return open_told(path, flags | O_LARGEFILE, mode);
}

static long mappings(void) {
    char text[65536];
    long lines = 0;
    ssize_t n;
    int fd = syscall(SYS_openat, AT_FDCWD, "/proc/self/maps", O_RDONLY | O_CLOEXEC, 0);
    if (fd < 0) return 0;
    while ((n = read(fd, text, sizeof text)) > 0)
        for (ssize_t i = 0; i < n; i++) lines += text[i] == '\n';
    close(fd);
    return lines;
}

// Counted at every 64th mapping of a thread: counting takes as long as the process has mappings.
static int at_limit(void) {
    static __thread unsigned calls;
    static __thread int reached;
    const char *limit = getenv("MAPPINGS");
    if (limit && calls++ % 64 == 0) reached = mappings() >= atol(limit);
    return reached;
}

void *mmap64(void *at, size_t len, int access, int flags, int fd, off64_t offset) {
    if (fd >= 0 && at_limit()) {
        errno = ENOMEM;
        return MAP_FAILED;
    }
    return (void *)syscall(SYS_mmap, at, len, access, flags, fd, offset);
}

void *mmap(void *at, size_t len, int access, int flags, int fd, off_t offset) {
    return mmap64(at, len, access, flags, fd, offset);
}
