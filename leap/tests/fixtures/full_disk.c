// Loaded only by a disposable fixture build: a disk that is full after FULL_AFTER bytes. All processes of the build count what they
// write below FULL_ROOT in the file FULL_COUNT, a file or folder made as one block. What does not fit fails with ENOSPC, and so
// does everything after it.
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <unistd.h>

#define BLOCK 4096
static _Atomic int64_t *used;
static int64_t limit = INT64_MAX;
static const char *root;

__attribute__((constructor)) static void start(void) {
    const char *count = getenv("FULL_COUNT"), *after = getenv("FULL_AFTER");
    root = getenv("FULL_ROOT");
    if (!count || !root) return;
    int fd = syscall(SYS_openat, AT_FDCWD, count, O_RDWR | O_CLOEXEC);
    if (fd < 0) return;
    void *map = mmap(NULL, sizeof(int64_t), PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    close(fd);
    if (map != MAP_FAILED) used = map;
    if (after && *after) limit = atoll(after);
}

static int below(const char *path) { return root && strncmp(path, root, strlen(root)) == 0; }

static int is_full(int64_t bytes) {
    if (*used <= limit && (*used += bytes) <= limit) return 0;
    errno = ENOSPC;
    return 1;
}

static int full_path(int dir, const char *path) {
    if (!used) return 0;
    if (path[0] != '/') {
        char at[64], base[4096];
        if (dir == AT_FDCWD) snprintf(at, sizeof at, "/proc/self/cwd");
        else snprintf(at, sizeof at, "/proc/self/fd/%d", dir);
        ssize_t n = readlink(at, base, sizeof base - 1);
        if (n <= 0) return 0;
        base[n] = 0;
        return below(base) && is_full(BLOCK);
    }
    return below(path) && is_full(BLOCK);
}

static int full_fd(int fd, int64_t bytes) {
    if (!used || bytes <= 0) return 0;
    char at[64], path[4096];
    snprintf(at, sizeof at, "/proc/self/fd/%d", fd);
    ssize_t n = readlink(at, path, sizeof path - 1);
    if (n <= 0) return 0;
    path[n] = 0;
    return below(path) && is_full(bytes);
}

ssize_t write(int fd, const void *buf, size_t n) { return full_fd(fd, n) ? -1 : syscall(SYS_write, fd, buf, n); }
ssize_t pwrite64(int fd, const void *buf, size_t n, off64_t at) { return full_fd(fd, n) ? -1 : syscall(SYS_pwrite64, fd, buf, n, at); }
ssize_t pwrite(int fd, const void *buf, size_t n, off_t at) { return pwrite64(fd, buf, n, at); }
ssize_t writev(int fd, const struct iovec *iov, int count) {
    int64_t n = 0;
    for (int i = 0; i < count; i++) n += iov[i].iov_len;
    return full_fd(fd, n) ? -1 : syscall(SYS_writev, fd, iov, count);
}
ssize_t copy_file_range(int src, off64_t *from, int dst, off64_t *to, size_t n, unsigned flags) {
    struct stat st;
    int64_t bytes = fstat(src, &st) == 0 && (int64_t)n > st.st_size ? st.st_size : (int64_t)n;
    return full_fd(dst, bytes) ? -1 : syscall(SYS_copy_file_range, src, from, dst, to, n, flags);
}
ssize_t sendfile64(int dst, int src, off64_t *from, size_t n) {
    struct stat st;
    int64_t bytes = fstat(src, &st) == 0 && (int64_t)n > st.st_size ? st.st_size : (int64_t)n;
    return full_fd(dst, bytes) ? -1 : syscall(SYS_sendfile, dst, src, from, n);
}
int fallocate64(int fd, int mode, off64_t at, off64_t n) { return full_fd(fd, n) ? -1 : syscall(SYS_fallocate, fd, mode, at, n); }

static int open_at(int dir, const char *path, int flags, mode_t mode) {
    if ((flags & O_CREAT) && syscall(SYS_faccessat, dir, path, F_OK) != 0 && full_path(dir, path)) return -1;
    errno = 0;
    return syscall(SYS_openat, dir, path, flags, mode);
}
#define MODE(flags) ({ mode_t m = 0; if ((flags) & O_CREAT || ((flags) & O_TMPFILE) == O_TMPFILE) { va_list a; va_start(a, flags); m = va_arg(a, mode_t); va_end(a); } m; })
int open64(const char *path, int flags, ...) { return open_at(AT_FDCWD, path, flags | O_LARGEFILE, MODE(flags)); }
int open(const char *path, int flags, ...) { return open_at(AT_FDCWD, path, flags, MODE(flags)); }
int openat64(int dir, const char *path, int flags, ...) { return open_at(dir, path, flags | O_LARGEFILE, MODE(flags)); }
int openat(int dir, const char *path, int flags, ...) { return open_at(dir, path, flags, MODE(flags)); }
int mkdir(const char *path, mode_t mode) {
    if (syscall(SYS_faccessat, AT_FDCWD, path, F_OK) != 0 && full_path(AT_FDCWD, path)) return -1;
    return syscall(SYS_mkdirat, AT_FDCWD, path, mode);
}
